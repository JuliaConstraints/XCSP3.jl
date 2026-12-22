const _SetAtom = Union{DomainInteger,String}
const _SetTerm = Union{Int,String}

struct _FiniteSetDomain
    kind::Symbol
    required::Vector{_SetAtom}
    possible::Vector{_SetAtom}
    empty_domain::Bool
end

_is_set_variable(variable) = variable isa GenericVariable && variable.kind in (:set, :symbolic_set)
const _INDEX_SET_RELATIONS = (:range, :roots)
_has_set_model(instance) = any(_is_set_variable, instance.variables) ||
    any(c -> c isa GenericConstraint && c.semantic in _INDEX_SET_RELATIONS, instance.constraints)

function _set_atoms(text, kind, budget)
    isempty(text) && return _SetAtom[]
    if kind === :symbolic_set
        atoms = _symbolic_domain(text)
        length(atoms) <= budget || throw(ArgumentError("XCSP3 set atom budget exceeded"))
        return _SetAtom[sort!(atoms)...]
    end
    domain = _parse_domain(text)
    _validate_search_domain(domain)
    sum(_domain_cardinality, domain) <= budget || throw(ArgumentError("XCSP3 set atom budget exceeded"))
    atoms = _SetAtom[]
    for entry in domain
        lower, upper = _domain_bounds(entry)
        append!(atoms, lower:upper)
    end
    return atoms
end

function _finite_set_domain(element, kind, budget)
    isempty(element.text) || throw(ArgumentError("expected named XCSP3 set bounds"))
    children = element.children
    isempty(children) && return _FiniteSetDomain(kind, _SetAtom[], _SetAtom[], true)
    tags = [child.tag for child in children]
    tags in (["possible"], ["required", "possible"]) &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("expected optional required and mandatory possible set bounds"))
    required = length(children) == 1 ? _SetAtom[] : _set_atoms(first(children).text, kind, budget)
    possible = _set_atoms(last(children).text, kind, budget - length(required))
    isdisjoint(required, possible) || throw(ArgumentError("required and possible XCSP3 set bounds must be disjoint"))
    return _FiniteSetDomain(kind, required, possible, false)
end

function _finite_set_domains(variables, layouts, max_variables, max_atoms)
    declarations = Dict{String,GenericVariable}()
    names = String[]
    domains = Dict{String,_FiniteSetDomain}()
    function add(name, domain)
        max_atoms -= length(domain.required) + length(domain.possible)
        max_atoms >= 0 || throw(ArgumentError("XCSP3 set atom budget exceeded"))
        domains[name] = domain
        push!(names, name)
    end
    for variable in variables
        id, kind, element = variable.id, variable.kind, variable.element
        _symbolic_atom(id)
        is_array = element.tag == "array"
        allowed = is_array ? ("id", "type", "size", "startIndex", "as") : ("id", "type", "as")
        (is_array || element.tag == "var") && get(element.attributes, "id", nothing) == id &&
            get(element.attributes, "type", nothing) == replace(String(kind), '_' => ' ') &&
            all(name -> name in allowed, keys(element.attributes)) || throw(ArgumentError("invalid XCSP3 set declaration"))
        alias = get(element.attributes, "as", nothing)
        source = variable
        if !isnothing(alias)
            source = get(declarations, alias, nothing)
            !isnothing(source) && source.kind === kind && source.element.tag == element.tag &&
                !haskey(source.element.attributes, "as") && isempty(element.text) && isempty(element.children) ||
                throw(ArgumentError("set alias $id requires an earlier matching concrete declaration"))
        end
        declarations[id] = variable
        body = source.element
        if !is_array
            max_variables > 0 || throw(ArgumentError("XCSP3 variable budget exceeded"))
            max_variables -= 1
            add(id, _finite_set_domain(body, kind, max_atoms))
            continue
        end
        layout = get(layouts, id, nothing)
        source_layout = get(layouts, source.id, nothing)
        !isnothing(layout) && !isnothing(source_layout) && layout.dimensions == source_layout.dimensions ||
            throw(ArgumentError("set array $id requires a matching shape"))
        cells = prod(big, layout.dimensions)
        cells <= max_variables || throw(ArgumentError("XCSP3 variable budget exceeded"))
        max_variables -= Int(cells)
        rules = _set_array_domains(body, source.id, kind, source_layout, max_atoms)
        for indices in CartesianIndices(Tuple(layout.dimensions))
            offsets = Tuple(indices) .- 1
            source_indices = Base.Checked.checked_add.(Tuple(source_layout.starts), offsets)
            domain = _solution_cell_domain(rules, source_indices, source.id)
            isnothing(domain) && continue
            actual = Base.Checked.checked_add.(Tuple(layout.starts), offsets)
            add(id * join("[$i]" for i in actual), domain)
        end
    end
    return (; names, domains, max_variables, max_atoms)
end

_set_domain_size(domain::_FiniteSetDomain) = length(domain.required) + length(domain.possible)

function _set_array_domains(body, id, kind, layout, budget)
    parse_domain(element, available) = _finite_set_domain(element, kind, available)
    return _bounded_array_domains(parse_domain, _set_domain_size, _FiniteSetDomain, body, id, layout, budget)
end

function _bounded_array_domains(parse_domain, domain_size, ::Type{D}, body, id, layout, budget) where {D}
    domains = Dict{String,D}()
    default = nothing
    if !isempty(body.children) && all(child -> child.tag == "domain", body.children)
        isempty(body.text) || throw(ArgumentError("invalid mixed XCSP3 array domains"))
        for (index, child) in enumerate(body.children)
            Set(keys(child.attributes)) == Set(("for",)) || throw(ArgumentError("array domain requires a selector"))
            selector = strip(child.attributes["for"])
            !isempty(selector) && !haskey(domains, selector) &&
                (selector != "others" || index == length(body.children)) ||
                throw(ArgumentError("invalid array domain selector"))
            domain = parse_domain(child, budget)
            budget -= domain_size(domain)
            domains[selector] = domain
        end
    else
        default = parse_domain(body, budget)
    end
    return _solution_array_domains(id, domains, default, layout)
end

struct _SetRelation
    kind::Symbol
    list::Vector{String}
    parameter::Union{Nothing,String,Symbol,NamedTuple}
end

struct _SetLogicalInteger
    source::CoreConstraint
    prepared::AbstractConstraint
end

function _prepare_set_relation(constraint, context)
    (; layouts, sets, integers, charge, value_limit, rows_left, max_grammar_work) = context
    relation = _set_relation(constraint, layouts, sets, integers, charge, value_limit)
    isnothing(relation) || return relation
    constraint isa CoreConstraint && constraint.semantic in _LOGICAL_CONSTRAINTS || return nothing
    children = _source_logical_children(constraint, layouts)
    prepared = map(child -> _prepare_set_relation(child, context), children)
    all(isnothing, prepared) && return nothing
    _logical_arity(constraint.semantic, length(children)) &&
        all(in(("id", "class", _REIFICATION_ATTRIBUTES...)), keys(constraint.attributes)) ||
        throw(ArgumentError("invalid XCSP3 logical form with set constraints"))
    charge(length(children))
    reification = _reification(constraint.attributes)
    isnothing(reification) || _require_binary_domain(integers, last(reification))
    operands = map(children, prepared) do child, set_child
        isnothing(set_child) || return set_child
        child isa CoreConstraint || throw(ArgumentError("unsupported XCSP3 logical child in a set model"))
        numeric = _prepare_integer_constraint(child, layouts, integers, rows_left; max_grammar_work)
        _validate_constraint_domains(numeric, integers)
        return _SetLogicalInteger(child, numeric)
    end
    return _SetRelation(:set_logic, String[], (; semantic = constraint.semantic, operands, reification, integers))
end

function _index_set_operand(text::AbstractString, sets, charge)
    if haskey(sets, text) && sets[text].kind === :set
        return text
    end
    startswith(text, "{") && endswith(text, "}") ||
        throw(ArgumentError("range and roots require an integer set variable or literal"))
    inner = strip(chop(text; head=1, tail=1))
    atoms = Set{DomainInteger}()
    isempty(inner) && return atoms
    charge(1 + count(==(','), inner))
    for token in split(inner, ',')
        atom = _tryparse_exact_integer(strip(token))
        isnothing(atom) && throw(ArgumentError("invalid integer in XCSP3 set literal"))
        push!(atoms, atom)
    end
    return atoms
end

function _index_set_relation(semantic, element, layouts, sets, integers, charge)
    children = element.children
    isempty(element.text) && [child.tag for child in children] == ["list", "index", "image"] &&
        all(in(("id", "class")), keys(element.attributes)) &&
        all(child -> isempty(child.children), children) ||
        throw(ArgumentError("range and roots require list, index and image"))
    scope, index, image = children
    all(==("startIndex"), keys(scope.attributes)) &&
        isempty(index.attributes) && isempty(image.attributes) ||
        throw(ArgumentError("invalid attributes on XCSP3 range or roots"))
    start = _tryparse_exact_integer(get(scope.attributes, "startIndex", "0"))
    isnothing(start) && throw(ArgumentError("invalid XCSP3 startIndex"))
    list = _parsed_scalar_list(scope.text, layouts)
    !isnothing(list) && length(list) >= 2 && all(in(keys(integers)), list) ||
        throw(ArgumentError("range and roots require at least two declared integer variables"))
    indices = _index_set_operand(index.text, sets, charge)
    images = _index_set_operand(image.text, sets, charge)
    return _SetRelation(semantic, list, (; start, indices, images))
end

function _set_relation(constraint, layouts, sets, integers, charge, value_limit)
    if constraint isa GenericConstraint
        semantic = constraint.semantic
        semantic in _INDEX_SET_RELATIONS &&
            return _index_set_relation(semantic, constraint.element, layouts, sets, integers, charge)
        semantic in (:partition, :all_intersecting) || return nothing
        element = constraint.element
    elseif constraint isa CoreConstraint
        semantic = constraint.semantic
        if semantic in (:sum, :count) && !isempty(sets)
            element = _symbolic_constraint_element(constraint)
            return _set_numeric_relation(semantic, element, layouts, sets, integers, charge)
        elseif semantic in (:element, :precedence) && !isempty(sets)
            return _set_connection_relation(semantic, _symbolic_constraint_element(constraint), layouts, sets, integers, charge)
        elseif semantic === :channel && !isempty(sets)
            return _set_channel_relation(_symbolic_constraint_element(constraint), layouts, sets, integers)
        elseif semantic === :intension && !isempty(sets)
            parsed = _parse_set_intension(_symbolic_constraint_element(constraint), sets, integers)
            isnothing(parsed) && return nothing
            return _SetRelation(:set_intension, sort!(collect(keys(parsed.kinds))), merge(parsed, (; value_limit)))
        end
        semantic in (:all_equal, :all_different, :ordered) || return nothing
        element = _symbolic_constraint_element(constraint)
    else
        return nothing
    end
    children = element.children
    texts = isempty(children) ? (element.text,) : (child.text for child in children if child.tag in ("list", "matrix"))
    if semantic in (:all_equal, :all_different, :ordered) &&
        !any(text -> any(name -> haskey(sets, name), _expanded_tokens(replace(text, r"[(),]" => ' '), layouts)), texts)
        return nothing
    end
    allowed = semantic === :partition ? ("id", "class", _REIFICATION_ATTRIBUTES...) :
        semantic === :all_intersecting ? ("id", "class", "case") :
        semantic === :ordered ? ("id", "class", "order") : ("id", "class")
    all(name -> name in allowed, keys(element.attributes)) &&
        all(child -> isempty(child.attributes) && isempty(child.children), children) ||
        throw(ArgumentError("unsupported attributes or children on XCSP3 set relation"))
    tags = [child.tag for child in children]
    if semantic === :ordered && get(element.attributes, "order", nothing) == "ind" &&
            length(tags) >= 3 && last(tags) == "operator" && all(==("list"), @view tags[1:end-1])
        operator = Symbol(last(children).text)
        operator in (:lt, :le, :ge, :gt) && isempty(element.text) ||
            throw(ArgumentError("XCSP3 set list ordering requires a numerical order operator"))
        lists = Vector{String}[]
        for child in @view children[1:end-1]
            row = _parsed_scalar_list(child.text, layouts)
            row === nothing && throw(ArgumentError("expected an integer set variable list"))
            !isempty(row) && all(name -> haskey(sets, name) && sets[name].kind === :set, row) ||
                throw(ArgumentError("XCSP3 set list ordering requires nonempty lists of integer set variables"))
            charge(length(row))
            push!(lists, row)
        end
        return _SetRelation(:set_ordered_indicator_lists, unique(collect(Iterators.flatten(lists))), (; lists, operator))
    end
    if isempty(children)
        text = element.text
    else
        first(tags) == "list" && isempty(element.text) || throw(ArgumentError("expected XCSP3 set scope"))
        text = first(children).text
    end
    list = _parsed_scalar_list(text, layouts)
    !isnothing(list) && length(list) >= 2 && all(name -> haskey(sets, name), list) ||
        throw(ArgumentError("expected at least two declared XCSP3 set variables"))
    kind = sets[first(list)].kind
    all(name -> sets[name].kind === kind, list) || throw(ArgumentError("set relation element types differ"))
    parameter = nothing
    if semantic === :partition
        tags == ["list", "value"] || throw(ArgumentError("partition requires a list and a target set"))
        parameter = last(children).text
        haskey(sets, parameter) && sets[parameter].kind === kind ||
            throw(ArgumentError("partition target must be a declared set of the same kind"))
        reification = _reification(element.attributes)
        if !isnothing(reification)
            _require_binary_domain(integers, last(reification))
            predicate = _SetRelation(semantic, list, parameter)
            return _SetRelation(:set_reified, String[], (; predicate, reification))
        end
    elseif semantic === :all_intersecting
        mode = get(element.attributes, "case", nothing)
        if isnothing(mode)
            tags == ["list", "condition"] || throw(ArgumentError("allIntersecting requires a numerical condition"))
            parameter = _counting_condition(last(children).text)
            if parameter.target isa AbstractString && !haskey(integers, parameter.target)
                throw(ArgumentError("allIntersecting condition requires a declared integer variable"))
            end
        else
            tags in (String[], ["list"]) && mode in ("disjoint", "overlapping") ||
                throw(ArgumentError("invalid allIntersecting case"))
            parameter = mode == "disjoint" ? (operator = :eq, target = 0) : (operator = :gt, target = 0)
        end
    elseif semantic === :ordered
        tags == ["list", "operator"] || throw(ArgumentError("set ordering requires an operator"))
        parameter = Symbol(last(children).text)
        order = get(element.attributes, "order", nothing)
        if order in ("bnd", "ind")
            kind === :set && parameter in (:lt, :le, :ge, :gt) ||
                throw(ArgumentError("XCSP3 bounds and indicator ordering require integer sets and a numerical order operator"))
            relation = order == "bnd" ? :set_ordered_bounds : :set_ordered_indicator
            return _SetRelation(relation, list, parameter)
        end
        haskey(element.attributes, "order") && throw(ArgumentError("unsupported XCSP3 set ordering"))
        parameter in (:subset, :subseq, :supseq, :supset) || throw(ArgumentError("unsupported XCSP3 set ordering"))
    elseif tags == ["list", "except"]
        tokens = _top_level_tokens(last(children).text)
        isempty(tokens) && throw(ArgumentError("set comparison requires at least one exception"))
        charge(length(tokens))
        parameter = (; exceptions = [_parse_set_literal(token, kind, charge) for token in tokens])
    else
        tags in (String[], ["list"]) || throw(ArgumentError("unsupported XCSP3 set comparison form"))
    end
    return _SetRelation(semantic, list, parameter)
end

_set_channel_index(origin, offset) = big(origin) + offset - 1

function _set_channel_relation(element, layouts, sets, integers)
    tags = [child.tag for child in element.children]
    tags in (["list", "list"], ["list", "value"]) || return nothing
    left_node, right_node = element.children
    left = _parsed_scalar_list(left_node.text, layouts)
    right = _parsed_scalar_list(right_node.text, layouts)
    left === nothing && return nothing
    right === nothing && return nothing
    (any(name -> haskey(sets, name), left) || any(name -> haskey(sets, name), right)) || return nothing
    isempty(element.text) && all(name -> name in ("id", "class"), keys(element.attributes)) &&
        all(child -> isempty(child.children), element.children) &&
        all(==("startIndex"), keys(left_node.attributes)) ||
        throw(ArgumentError("invalid XCSP3 set channel syntax"))
    !isempty(right) && all(name -> haskey(sets, name) && sets[name].kind === :set, right) ||
        throw(ArgumentError("set channel requires declared integer sets on its right side"))
    first_index = _tryparse_exact_integer(get(left_node.attributes, "startIndex", "0"))
    isnothing(first_index) && throw(ArgumentError("invalid XCSP3 first channel offset"))
    if last(tags) == "value"
        length(left) >= 2 && length(right) == 1 && isempty(right_node.attributes) ||
            throw(ArgumentError("Boolean set channel requires a Boolean list and one set"))
        for name in left
            _require_binary_domain(integers, name)
        end
        return _SetRelation(:set_bool_channel, left, (; first_index, set = only(right)))
    end
    all(==("startIndex"), keys(right_node.attributes)) ||
        throw(ArgumentError("invalid XCSP3 second channel attributes"))
    second_index = _tryparse_exact_integer(get(right_node.attributes, "startIndex", "0"))
    isnothing(second_index) && throw(ArgumentError("invalid XCSP3 second channel offset"))
    uses_sets = all(name -> haskey(sets, name) && sets[name].kind === :set, left)
    if uses_sets
        length(left) >= 2 && length(right) >= 2 ||
            throw(ArgumentError("set inverse channel requires two lists of at least two sets"))
    else
        !isempty(left) && all(name -> haskey(integers, name), left) ||
            throw(ArgumentError("channel left side must be all integer sets or all integer variables"))
    end
    return _SetRelation(:set_inverse_channel, left, (; first_index, second_index, right, uses_sets))
end

function _set_connection_relation(semantic, element, layouts, sets, integers, charge)
    children = element.children
    tags = [child.tag for child in children]
    shape = semantic === :element ? tags in (["list","value"], ["list","index","value"]) :
        tags == ["list","values"]
    shape || return nothing
    scope = first(children)
    list = _parsed_scalar_list(scope.text, layouts)
    list === nothing && return nothing
    any(name -> haskey(sets, name), list) || return nothing
    isempty(element.text) && all(name -> name in ("id","class"), keys(element.attributes)) &&
        all(child -> isempty(child.children), children) ||
        throw(ArgumentError("invalid XCSP3 set connection syntax"))
    length(list) >= 2 && all(name -> haskey(sets, name), list) ||
        throw(ArgumentError("set connections require at least two declared set variables"))
    kind = sets[first(list)].kind
    all(name -> sets[name].kind === kind, list) || throw(ArgumentError("set connection element types differ"))
    if semantic === :element
        all(==("startIndex"), keys(scope.attributes)) && all(child -> isempty(child.attributes), children[2:end]) ||
            throw(ArgumentError("invalid attributes on XCSP3 set element"))
        start = _tryparse_exact_integer(get(scope.attributes, "startIndex", "0"))
        isnothing(start) && throw(ArgumentError("invalid XCSP3 set element offset"))
        index = length(children) == 3 ? children[2].text : nothing
        isnothing(index) || haskey(integers, index) ||
            throw(ArgumentError("XCSP3 set element index must be a declared integer variable"))
        text = last(children).text
        target = if haskey(sets, text)
            sets[text].kind === kind || throw(ArgumentError("XCSP3 set element target has a different set kind"))
            text
        else
            _parse_set_literal(text, kind, charge)
        end
        return _SetRelation(:set_element, list, (; start, index, target))
    end
    values_node = last(children)
    kind === :set && isempty(scope.attributes) && all(==("covered"), keys(values_node.attributes)) ||
        throw(ArgumentError("XCSP3 set precedence requires integer sets and optional coverage"))
    values = _parse_integer_literal.(_tokens(values_node.text))
    length(values) >= 2 && allunique(values) ||
        throw(ArgumentError("set precedence requires two or more distinct integer values"))
    covered = parse(Bool, get(values_node.attributes, "covered", "false"))
    return _SetRelation(:set_precedence, list, (; values, covered))
end

function _set_numeric_relation(semantic, element, layouts, sets, integers, charge)
    children = element.children
    tags = [child.tag for child in children]
    wanted = semantic === :sum ? ["index", "coeffs", "condition"] : ["list", "values", "condition"]
    tags == wanted || return nothing
    scope, coefficients, bound = children
    list = _parsed_scalar_list(scope.text, layouts)
    list === nothing && return nothing
    any(name -> haskey(sets, name), list) || return nothing
    isempty(element.text) && all(name -> name in ("id", "class"), keys(element.attributes)) &&
        all(child -> isempty(child.children), children) && isempty(scope.attributes) && isempty(bound.attributes) ||
        throw(ArgumentError("invalid XCSP3 set counting or summing syntax"))
    all(name -> haskey(sets, name), list) || throw(ArgumentError("expected declared set variables in the scope"))
    condition = _parse_open_integer_condition(bound.text)
    _validate_counting_condition(condition; allow_unbounded = true)
    condition.target isa AbstractString && !haskey(integers, condition.target) &&
        throw(ArgumentError("set counting and summing require a declared integer condition operand"))
    if semantic === :sum
        length(list) == 1 && sets[only(list)].kind === :set &&
            all(==("startIndex"), keys(coefficients.attributes)) ||
            throw(ArgumentError("set sum requires one integer index set and an optional coefficient offset"))
        start = _tryparse_exact_integer(get(coefficients.attributes, "startIndex", "0"))
        tokens = _tokens(coefficients.text)
        !isnothing(start) && !isempty(tokens) || throw(ArgumentError("invalid set sum coefficient list"))
        charge(length(tokens))
        weights = _parse_integer_literal.(tokens)
        return _SetRelation(:set_sum, list, (; start, weights, condition))
    end
    length(list) >= 2 && isempty(coefficients.attributes) ||
        throw(ArgumentError("set count requires at least two set variables and a target list"))
    kind = sets[first(list)].kind
    all(name -> sets[name].kind === kind, list) || throw(ArgumentError("set count element types differ"))
    tokens = _top_level_tokens(coefficients.text)
    isempty(tokens) && throw(ArgumentError("set count requires at least one target"))
    if all(token -> _is_scalar_reference(token) || occursin('[', token), tokens)
        targets = _parsed_scalar_list(coefficients.text, layouts)
        !isnothing(targets) && !isempty(targets) &&
            all(name -> haskey(sets, name) && sets[name].kind === kind, targets) ||
            throw(ArgumentError("set count targets must be declared set variables of the same kind"))
    else
        targets = [_parse_set_literal(token, kind, charge) for token in tokens]
    end
    return _SetRelation(:set_count, list, (; targets, condition))
end

function _parse_set_literal(token::AbstractString, kind, charge)
    inner = if startswith(token, "set(") && endswith(token, ')')
        chop(token; head = 4, tail = 1)
    elseif startswith(token, '{') && endswith(token, '}')
        chop(token; head = 1, tail = 1)
    else
        throw(ArgumentError("expected an XCSP3 set literal"))
    end
    isempty(strip(inner)) && return Set{_SetAtom}()
    parts = split(inner, ',')
    charge(length(parts))
    return kind === :set ? Set(_parse_integer_literal.(strip.(parts))) :
        Set(_symbolic_atom.(strip.(parts)))
end

_set_operand(operand::String, assignment) = assignment[operand]
_set_operand(operand::AbstractSet, assignment) = operand

function _set_reified_truth(reification, valid, assignment)
    isnothing(reification) && return valid
    attribute, variable = reification
    return _reified_truth(Symbol(attribute), _assigned_integer(assignment, variable) == 1, valid)
end

function _satisfies_set_relation(relation, assignment)
    list = [assignment[name] for name in relation.list]
    kind, parameter = relation.kind, relation.parameter
    if kind === :set_logic
        (; semantic, operands, reification, integers) = parameter
        truth = map(operands) do child
            child isa _SetRelation ? _satisfies_set_relation(child, assignment) :
                _verify_core_constraint(child.prepared, assignment, integers)
        end
        return _set_reified_truth(reification, _logical_truth(semantic, truth), assignment)
    elseif kind === :set_reified
        valid = _satisfies_set_relation(parameter.predicate, assignment)
        return _set_reified_truth(parameter.reification, valid, assignment)
    elseif kind === :set_intension
        return _satisfies_set_intension(parameter, assignment)
    elseif kind === :set_bool_channel
        (; first_index, set) = parameter
        expected = Set(_set_channel_index(first_index, i) for i in eachindex(list) if list[i] == 1)
        return assignment[set] == expected
    elseif kind === :set_inverse_channel
        (; first_index, second_index, right, uses_sets) = parameter
        if uses_sets
            all(set -> all(atom -> second_index <= atom < big(second_index) + length(right), set), list) ||
                return false
        else
            all(value -> second_index <= value < big(second_index) + length(right), list) || return false
        end
        for (j, name) in enumerate(right)
            target = _set_channel_index(second_index, j)
            expected = Set(_set_channel_index(first_index, i) for i in eachindex(list)
                if uses_sets ? target in list[i] : target == list[i])
            assignment[name] == expected || return false
        end
        return true
    elseif kind === :set_sum
        (; start, weights, condition) = parameter
        source = only(list)
        total = sum((big(weight) for (offset, weight) in enumerate(weights)
            if big(start) + offset - 1 in source); init = big(0))
        return _satisfies_counting_condition(condition, total, assignment)
    elseif kind === :set_count
        targets = [_set_operand(target, assignment) for target in parameter.targets]
        return _satisfies_counting_condition(parameter.condition, count(in(targets), list), assignment)
    elseif kind === :set_element
        (; start, index, target) = parameter
        value = _set_operand(target, assignment)
        isnothing(index) && return value in list
        selected = assignment[index]
        selected isa Integer || return false
        selected isa Bool && return false
        position = big(selected) - start + 1
        return 1 <= position <= length(list) && list[Int(position)] == value
    elseif kind === :set_precedence
        (; values, covered) = parameter
        for (earlier, later) in zip(values, Iterators.drop(values, 1))
            successor = findfirst(set -> later in set, list)
            if !isnothing(successor)
                predecessor = findfirst(set -> earlier in set, list)
                !isnothing(predecessor) && predecessor < successor || return false
            end
        end
        return !covered || any(set -> last(values) in set, list)
    elseif kind in _INDEX_SET_RELATIONS
        (; start, indices, images) = parameter
        index_set = _set_operand(indices, assignment)
        image_set = _set_operand(images, assignment)
        if kind === :range
            return Set(value for (i, value) in enumerate(list) if big(start) + i - 1 in index_set) == image_set
        end
        return Set(big(start) + i - 1 for (i, value) in enumerate(list) if value in image_set) == index_set
    elseif kind === :partition
        target = assignment[parameter]
        return all(set -> issubset(set, target), list) &&
            all(atom -> count(set -> atom in set, list) == 1, target)
    elseif kind === :all_intersecting
        return all(_satisfies_counting_condition(parameter, length(intersect(list[i], list[j])), assignment)
            for i in 1:length(list)-1 for j in i+1:length(list))
    elseif kind === :set_ordered_bounds
        all(!isempty, list) || return false
        return all(_compare_integer_condition(parameter, maximum(left), minimum(right))
            for (left, right) in zip(list, Iterators.drop(list, 1)))
    elseif kind in (:set_ordered_indicator, :set_ordered_indicator_lists)
        sets = [Tuple(sort!(collect(set))) for set in list]
        ordered, operator = if kind === :set_ordered_indicator
            sets, parameter
        else
            by_name = Dict(zip(relation.list, sets))
            [Tuple(by_name[name] for name in row) for row in parameter.lists], parameter.operator
        end
        operator in (:gt, :ge) && reverse!(ordered)
        strict = operator in (:lt, :gt)
        return all(strict ? isless(left, right) : !isless(right, left)
            for (left, right) in zip(ordered, Iterators.drop(ordered, 1)))
    elseif kind in (:all_different, :all_equal) && !isnothing(parameter)
        equal = kind === :all_equal
        retained = filter(!in(parameter.exceptions), list)
        return equal ? allequal(retained) : allunique(retained)
    elseif kind === :all_different
        return all(list[i] != list[j] for i in 1:length(list)-1 for j in i+1:length(list))
    elseif kind === :all_equal
        return allequal(list)
    end
    increasing = parameter in (:subset, :subseq)
    strict = parameter in (:subset, :supset)
    ordered = increasing ? list : reverse(list)
    return all(issubset(left, right) && (!strict || length(left) < length(right))
        for (left, right) in zip(ordered, Iterators.drop(ordered, 1)))
end

function _set_sum!(constraints, terms, operator, target; coeffs = nothing, reified_by = nothing)
    if operator in (:in, :notin) && target isa Tuple
        lower, upper = target
        if isnothing(lower) && isnothing(upper)
            return operator === :in ? nothing : _set_sum!(constraints, _SetTerm[0], :eq, 1)
        elseif isnothing(lower)
            operator, target = operator === :in ? (:le, upper) : (:gt, upper)
        elseif isnothing(upper)
            operator, target = operator === :in ? (:ge, lower) : (:lt, lower)
        end
    end
    list = isempty(terms) ? _SetTerm[0] : terms
    coeffs = isempty(terms) ? nothing : coeffs
    condition = (; operator, target)
    attributes = isnothing(reified_by) ? Dict{String,String}() : Dict("reifiedBy" => reified_by)
    push!(constraints, CoreConstraint(nothing, :sum, (; list, coeffs, condition), attributes))
    return nothing
end

function _set_pair_bit!(context, x, y, difference)
    if x == y
        return difference ? 0 : x
    elseif x isa Int && y isa Int
        return difference ? Int(x != y) : x * y
    elseif !difference
        x isa Int && return iszero(x) ? 0 : y
        y isa Int && return iszero(y) ? 0 : x
    end
    result = context.fresh()
    constraints = context.constraints
    if difference
        _set_sum!(constraints, _SetTerm[result, x, y], :ge, 0; coeffs = [1,-1,1])
        _set_sum!(constraints, _SetTerm[result, x, y], :ge, 0; coeffs = [1,1,-1])
        _set_sum!(constraints, _SetTerm[result, x, y], :le, 0; coeffs = [1,-1,-1])
        _set_sum!(constraints, _SetTerm[result, x, y], :le, 2)
    else
        _set_sum!(constraints, _SetTerm[result, x], :le, 0; coeffs = [1,-1])
        _set_sum!(constraints, _SetTerm[result, y], :le, 0; coeffs = [1,-1])
        _set_sum!(constraints, _SetTerm[result, x, y], :ge, -1; coeffs = [1,-1,-1])
    end
    return result
end

function _set_universe(memberships)
    atoms = Set{_SetAtom}()
    for members in memberships
        union!(atoms, keys(members))
    end
    return sort!(collect(atoms))
end

_set_members(operand::String, members) = members[operand]
_set_members(operand::AbstractSet, members) = Dict{_SetAtom,_SetTerm}(atom => 1 for atom in operand)

function _set_value_bit!(context, name, atom)
    return get!(context.value_bits, (name, atom)) do
        bit = context.fresh()
        expression = parse_expression("eq($bit,eq($name,$atom))")
        push!(context.constraints, CoreConstraint(nothing, :intension, (; expression, wrapped=false)))
        bit
    end
end

function _lower_index_set_relation!(context, relation, members, domains)
    (; start, indices, images) = relation.parameter
    index_bits, image_bits = _set_members(indices, members), _set_members(images, members)
    first_index, end_index = big(start), big(start) + length(relation.list)
    is_range = relation.kind === :range
    paths = Dict{DomainInteger,Vector{_SetTerm}}()
    context.charge(big(length(index_bits)) + length(image_bits) + length(relation.list))
    for (position, name) in enumerate(relation.list)
        index = first_index + position - 1
        selected = get(index_bits, index, 0)
        is_range && selected == 0 && continue
        domain = domains[name]
        width = sum(_domain_cardinality, domain)
        context.charge(width)
        matches = _SetTerm[]
        for entry in domain
            lower, upper = _domain_bounds(entry)
            for atom in lower:upper
                present = get(image_bits, atom, 0)
                is_range || present != 0 || continue
                value = width == 1 ? 1 : _set_value_bit!(context, name, atom)
                if is_range
                    # A selected value must belong to the image, and every image atom needs a witness.
                    path = _set_pair_bit!(context, selected, value, false)
                    _set_sum!(context.constraints, _SetTerm[path], :le, present)
                    present != 0 && push!(get!(() -> _SetTerm[], paths, atom), path)
                else
                    push!(matches, _set_pair_bit!(context, present, value, false))
                end
            end
        end
        is_range || _set_sum!(context.constraints, matches, :eq, selected)
    end
    if is_range
        for (atom, bit) in image_bits
            _set_sum!(context.constraints, get(paths, atom, _SetTerm[]), :ge, bit)
        end
    else
        for (index, bit) in index_bits
            first_index <= index < end_index || _set_sum!(context.constraints, _SetTerm[bit], :eq, 0)
        end
    end
    return nothing
end

function _set_exact_match_bit!(context, left, right)
    atoms = _set_universe((left, right))
    context.charge(length(atoms))
    differences = _SetTerm[_set_pair_bit!(context, get(left, atom, 0), get(right, atom, 0), true) for atom in atoms]
    1 in differences && return 0
    filter!(!=(0), differences)
    isempty(differences) && return 1
    equal = context.fresh()
    _set_sum!(context.constraints, _SetTerm[differences; equal], :ge, 1)
    _set_sum!(context.constraints, _SetTerm[differences; equal], :le, length(differences);
        coeffs = [ones(Int, length(differences)); length(differences)])
    return equal
end

function _set_any_match_bit!(context, matches)
    1 in matches && return 1
    filter!(!=(0), matches)
    isempty(matches) && return 0
    length(matches) == 1 && return only(matches)
    present = context.fresh()
    _set_sum!(context.constraints, _SetTerm[matches; present], :ge, 0;
        coeffs = [ones(Int, length(matches)); -1])
    _set_sum!(context.constraints, _SetTerm[matches; present], :le, 0;
        coeffs = [ones(Int, length(matches)); -length(matches)])
    return present
end

function _restrict_channel_members!(context, members, first_index, count)
    context.charge(length(members))
    stop = big(first_index) + count
    for (atom, bit) in members
        first_index <= atom < stop || _set_sum!(context.constraints, _SetTerm[bit], :eq, 0)
    end
end

function _lower_set_channel!(context, relation, members, domains)
    left_names = relation.list
    parameters = relation.parameter
    first_index = parameters.first_index
    if relation.kind === :set_bool_channel
        bits = members[parameters.set]
        _restrict_channel_members!(context, bits, first_index, length(left_names))
        context.charge(length(left_names))
        for (i, name) in enumerate(left_names)
            membership = get(bits, _set_channel_index(first_index, i), 0)
            _set_sum!(context.constraints, _SetTerm[name], :eq, membership)
        end
        return nothing
    end
    (; second_index, right, uses_sets) = parameters
    right_bits = [members[name] for name in right]
    context.charge(big(length(left_names)) * length(right))
    for bits in right_bits
        _restrict_channel_members!(context, bits, first_index, length(left_names))
    end
    constraints = context.constraints
    for (i, name) in enumerate(left_names)
        atom = _set_channel_index(first_index, i)
        if uses_sets
            left_bits = members[name]
            _restrict_channel_members!(context, left_bits, second_index, length(right))
            for (j, bits) in enumerate(right_bits)
                _set_sum!(constraints, _SetTerm[get(left_bits, _set_channel_index(second_index, j), 0)], :eq, get(bits, atom, 0))
            end
        else
            row = _SetTerm[]
            for (j, bits) in enumerate(right_bits)
                index = _set_channel_index(second_index, j)
                membership = get(bits, atom, 0)
                equal = _solution_domain_contains(domains[name], index) ? _set_value_bit!(context, name, index) : 0
                _set_sum!(constraints, _SetTerm[equal], :eq, membership)
                push!(row, membership)
            end
            _set_sum!(constraints, row, :eq, 1)
        end
    end
    return nothing
end

function _lower_set_bounds_order!(context, scope, operator)
    constraints = context.constraints
    for members in scope
        context.charge(length(members))
        # The XCSP3 formula uses extrema, which require nonempty operands.
        _set_sum!(constraints, collect(values(members)), :ge, 1)
    end
    ascending = operator in (:lt, :le)
    include_equal = operator in (:lt, :ge)
    for (left, right) in zip(scope, Iterators.drop(scope, 1))
        context.charge(big(length(left)) + length(right))
        # Track whether the left set contains any value above the current right value.
        seen = 0
        witnesses = _SetTerm[]
        for atom in Iterators.reverse(_set_universe((left, right)))
            member = get(left, atom, 0)
            right_member = get(right, atom, 0)
            through_atom = _set_any_match_bit!(context, _SetTerm[seen, member])
            candidate = include_equal ? through_atom : seen
            if ascending
                _set_sum!(constraints, _SetTerm[candidate, right_member], :le, 1)
            else
                push!(witnesses, _set_pair_bit!(context, candidate, right_member, false))
            end
            seen = through_atom
        end
        ascending || _set_sum!(constraints, witnesses, :ge, 1)
    end
    return nothing
end

function _lower_set_indicator_order!(context, scope, operator; compare_lists = false)
    operator in (:gt, :ge) && reverse!(scope)
    strict = operator in (:lt, :gt)
    for (left, right) in zip(scope, Iterators.drop(scope, 1))
        if compare_lists
            ordered = Int(strict ? length(left) < length(right) : length(left) <= length(right))
            for i in min(length(left), length(right)):-1:1
                ordered = _set_indicator_order_bit!(context, left[i], right[i], ordered)
            end
        else
            ordered = _set_indicator_order_bit!(context, left, right, Int(!strict))
        end
        _set_sum!(context.constraints, _SetTerm[ordered], :eq, 1)
    end
    return nothing
end

function _set_indicator_order_bit!(context, left, right, ordered)
    context.charge(big(length(left)) + length(right))
    left_present = right_present = 0
    for atom in Iterators.reverse(_set_universe((left, right)))
        x = get(left, atom, 0)
        y = get(right, atom, 0)
        different = _set_pair_bit!(context, x, y, true)
        same = _set_pair_bit!(context, different, 1, true)
        preserve_order = _set_pair_bit!(context, same, ordered, false)
        # At the first differing atom, the side without that atom is
        # smaller only if it has no larger atom left to compare.
        left_has_smaller_atom = _set_pair_bit!(context, x, right_present, false)
        left_is_exhausted = _set_pair_bit!(context, left_present, 1, true)
        right_has_smaller_atom = _set_pair_bit!(context, y, left_is_exhausted, false)
        wins_at_atom = _set_any_match_bit!(context, _SetTerm[left_has_smaller_atom, right_has_smaller_atom])
        changed_order = _set_pair_bit!(context, different, wins_at_atom, false)
        ordered = _set_any_match_bit!(context, _SetTerm[preserve_order, changed_order])
        left_present = _set_any_match_bit!(context, _SetTerm[left_present, x])
        right_present = _set_any_match_bit!(context, _SetTerm[right_present, y])
    end
    return ordered
end

function _set_logic_atom(term)
    expression = parse_expression("eq($term,1)")
    return CoreConstraint(nothing, :intension, (; expression, wrapped = false))
end

function _set_predicate_scope(relation)
    kind, parameter = relation.kind, relation.parameter
    extras = if kind === :partition
        (parameter,)
    elseif kind === :set_bool_channel
        (parameter.set,)
    elseif kind === :set_inverse_channel
        parameter.right
    elseif kind === :set_count
        Iterators.flatten((parameter.targets, (parameter.condition.target,)))
    elseif kind === :set_sum
        (parameter.condition.target,)
    elseif kind in _INDEX_SET_RELATIONS
        (parameter.indices, parameter.images)
    elseif kind === :set_element
        (parameter.index, parameter.target)
    elseif kind === :all_intersecting
        (parameter.target,)
    elseif kind in (:set_intension, :set_precedence, :set_ordered_bounds, :set_ordered_indicator,
            :set_ordered_indicator_lists, :ordered, :all_equal, :all_different)
        ()
    else
        throw(ArgumentError("unsupported XCSP3 set predicate in a logical constraint"))
    end
    return sort!(unique([relation.list; String[name for name in extras if name isa AbstractString]]))
end

function _lower_set_predicate_table!(context, relation, members, domains)
    scope = _set_predicate_scope(relation)
    integer_names = filter(!in(keys(members)), scope)
    set_names = filter(in(keys(members)), scope)
    bit_names = sort!(unique(String[bit for name in set_names for bit in values(members[name]) if bit isa String]))
    encoded_names = [integer_names; bit_names]
    widths = [sum(_domain_cardinality, domains[name]; init = big(0)) for name in integer_names]
    combinations = prod(widths; init = big(1)) * (big(1) << length(bit_names))
    context.charge(combinations)
    choices = [DomainInteger[value for entry in domains[name]
        for value in first(_domain_bounds(entry)):last(_domain_bounds(entry))] for name in integer_names]
    append!(choices, [DomainInteger[0, 1] for _ in bit_names])
    rows = Tuple[]
    for row in Iterators.product(choices...)
        assignment = Dict{String,Any}(zip(encoded_names, row))
        for name in set_names
            assignment[name] = Set{_SetAtom}(atom for (atom, bit) in members[name]
                if (bit isa Int ? bit : assignment[bit]) == 1)
        end
        push!(rows, (row..., Int(_satisfies_set_relation(relation, assignment))))
    end
    isempty(encoded_names) && return _set_logic_atom(only(only(rows)))
    output = context.fresh()
    push!(context.constraints, CoreConstraint(nothing, :extension,
        (; list = [encoded_names; output], positive = true, entries = sort!(rows))))
    return _set_logic_atom(output)
end

function _lower_set_partition_predicate!(context, relation, members)
    scope = [members[name] for name in relation.list]
    target = members[relation.parameter]
    atoms = _set_universe([scope; [target]])
    context.charge(big(length(atoms)) * length(scope))
    isempty(atoms) && return _set_logic_atom(1)
    children = CoreConstraint[]
    for atom in atoms
        output = context.fresh()
        terms = _SetTerm[get(set, atom, 0) for set in scope]
        _set_sum!(context.constraints, terms, :eq, get(target, atom, 0); reified_by = output)
        push!(children, _set_logic_atom(output))
    end
    return length(children) == 1 ? only(children) : CoreConstraint(nothing, :and, (; children))
end

function _lower_set_predicate!(context, relation, members, domains)
    kind = relation.kind
    kind === :partition && return _lower_set_partition_predicate!(context, relation, members)
    if kind === :set_reified
        (; predicate, reification) = relation.parameter
        body = _lower_set_predicate!(context, predicate, members, domains)
        return CoreConstraint(body.id, body.semantic, body.arguments, Dict(reification))
    end
    kind === :set_logic || return _lower_set_predicate_table!(context, relation, members, domains)
    (; semantic, operands, reification) = relation.parameter
    children = CoreConstraint[child isa _SetRelation ? _lower_set_predicate!(context, child, members, domains) :
        child.source for child in operands]
    attributes = isnothing(reification) ? Dict{String,String}() : Dict(reification)
    return CoreConstraint(nothing, semantic, (; children), attributes)
end

function _lower_set_relation!(context, relation, members, domains)
    kind, parameter = relation.kind, relation.parameter
    if kind in (:set_logic, :set_reified)
        push!(context.constraints, _lower_set_predicate!(context, relation, members, domains))
        return nothing
    end
    kind in _INDEX_SET_RELATIONS && return _lower_index_set_relation!(context, relation, members, domains)
    kind in (:set_bool_channel, :set_inverse_channel) && return _lower_set_channel!(context, relation, members, domains)
    kind === :set_intension && return _lower_set_intension!(context, relation, members, domains)
    if kind === :set_ordered_indicator_lists
        lists = [[members[name] for name in row] for row in parameter.lists]
        return _lower_set_indicator_order!(context, lists, parameter.operator; compare_lists = true)
    end
    scope = [members[name] for name in relation.list]
    kind === :set_ordered_bounds && return _lower_set_bounds_order!(context, scope, parameter)
    kind === :set_ordered_indicator && return _lower_set_indicator_order!(context, scope, parameter)
    constraints = context.constraints
    if kind in (:all_different, :all_equal) && !isnothing(parameter)
        n = length(scope)
        context.charge(big(n) * length(parameter.exceptions) + binomial(big(n), 2))
        exceptions = [_set_members(value, members) for value in parameter.exceptions]
        ignored = [_set_any_match_bit!(context,
            _SetTerm[_set_exact_match_bit!(context, set, exception) for exception in exceptions]) for set in scope]
        for i in 1:n-1, j in i+1:n
            equal = _set_exact_match_bit!(context, scope[i], scope[j])
            if kind === :all_equal
                _set_sum!(constraints, _SetTerm[equal, ignored[i], ignored[j]], :ge, 1)
            else
                _set_sum!(constraints, _SetTerm[equal], :le, ignored[i])
            end
        end
        return nothing
    end
    if kind === :set_sum
        (; start, weights, condition) = parameter
        terms = _SetTerm[get(only(scope), big(start) + offset - 1, 0) for offset in eachindex(weights)]
        _set_sum!(constraints, terms, condition.operator, condition.target; coeffs = weights)
        return nothing
    elseif kind === :set_count
        targets = [_set_members(target, members) for target in parameter.targets]
        context.charge(big(length(scope)) * length(targets))
        terms = _SetTerm[]
        for set in scope
            matches = _SetTerm[_set_exact_match_bit!(context, set, target) for target in targets]
            push!(terms, _set_any_match_bit!(context, matches))
        end
        (; operator, target) = parameter.condition
        _set_sum!(constraints, terms, operator, target)
        return nothing
    elseif kind === :set_element
        (; start, index, target) = parameter
        target_bits = _set_members(target, members)
        context.charge(length(scope))
        if isnothing(index)
            matches = _SetTerm[_set_exact_match_bit!(context, set, target_bits) for set in scope]
            _set_sum!(constraints, matches, :ge, 1)
        else
            chosen = _SetTerm[]
            for (offset, set) in enumerate(scope)
                position = big(start) + offset - 1
                _solution_domain_contains(domains[index], position) || continue
                pick = _set_value_bit!(context, index, position)
                match = _set_exact_match_bit!(context, set, target_bits)
                _set_sum!(constraints, _SetTerm[pick], :le, match)
                push!(chosen, pick)
            end
            _set_sum!(constraints, chosen, :eq, 1)
        end
        return nothing
    elseif kind === :set_precedence
        tracked = parameter.values
        context.charge(big(length(scope)) * length(tracked))
        for (earlier, later) in zip(tracked, Iterators.drop(tracked, 1))
            seen = 0
            for (position, set) in enumerate(scope)
                _set_sum!(constraints, _SetTerm[get(set, later, 0)], :le, seen)
                if position < length(scope)
                    seen = _set_any_match_bit!(context, _SetTerm[seen, get(set, earlier, 0)])
                end
            end
        end
        parameter.covered && _set_sum!(constraints, _SetTerm[get(set, last(tracked), 0) for set in scope], :ge, 1)
        return nothing
    elseif kind === :partition
        target = members[parameter]
        atoms = _set_universe([scope; [target]])
        context.charge(big(length(atoms)) * length(scope))
        for atom in atoms
            terms = _SetTerm[get(set, atom, 0) for set in scope]
            _set_sum!(constraints, terms, :eq, get(target, atom, 0))
        end
        return nothing
    elseif kind === :all_intersecting && parameter.operator === :eq && parameter.target == 0
        atoms = _set_universe(scope)
        context.charge(big(length(atoms)) * length(scope))
        for atom in atoms
            _set_sum!(constraints, _SetTerm[get(set, atom, 0) for set in scope], :le, 1)
        end
        return nothing
    end
    adjacent = kind in (:ordered, :all_equal)
    n = length(scope)
    context.charge(adjacent ? n - 1 : binomial(big(n), 2))
    if kind === :ordered && parameter in (:supseq, :supset)
        reverse!(scope)
    end
    for i in 1:n-1, j in i+1:(adjacent ? i+1 : n)
        left, right = scope[i], scope[j]
        if kind === :all_intersecting
            context.charge(min(length(left), length(right)))
            atoms = sort!(collect(intersect(keys(left), keys(right))))
            terms = _SetTerm[_set_pair_bit!(context, left[atom], right[atom], false) for atom in atoms]
            if parameter.operator === :notin || (parameter.operator === :in && !(parameter.target isa Tuple))
                # A single count variable keeps the membership table local in the MOI profile.
                total = context.fresh([(0, length(terms))])
                _set_sum!(constraints, terms, :eq, total)
                terms = _SetTerm[total]
            end
            _set_sum!(constraints, terms, parameter.operator, parameter.target)
        else
            context.charge(big(length(left)) + length(right))
            atoms = _set_universe((left, right))
            if kind === :all_different
                terms = _SetTerm[_set_pair_bit!(context, get(left, atom, 0), get(right, atom, 0), true) for atom in atoms]
                _set_sum!(constraints, terms, :ge, 1)
                continue
            end
            operator = kind === :all_equal ? :eq : :le
            for atom in atoms
                _set_sum!(constraints, _SetTerm[get(left, atom, 0)], operator, get(right, atom, 0))
            end
            if kind === :ordered && parameter in (:subset, :supset)
                terms = _SetTerm[values(left)..., values(right)...]
                coeffs = [ones(Int, length(left)); fill(-1, length(right))]
                _set_sum!(constraints, terms, :lt, 0; coeffs)
            end
        end
    end
    return nothing
end

function _lower_set_extremum!(context, members, operator)
    atoms = sort!(DomainInteger[atom for atom in keys(members)])
    context.charge(length(atoms))
    if isempty(atoms)
        _set_sum!(context.constraints, _SetTerm[0], :eq, 1)
        return context.fresh([0])
    end
    target = context.fresh(atoms)
    seen = 0
    entries = operator === :min ? atoms : reverse(atoms)
    prefixes = _SetTerm[]
    for atom in entries
        seen = _set_any_match_bit!(context, _SetTerm[seen, members[atom]])
        push!(prefixes, seen)
    end
    _set_sum!(context.constraints, _SetTerm[pop!(prefixes)], :eq, 1)
    if length(entries) > 1
        # The first present atom is indexed by one plus the number of empty prefixes.
        index = context.fresh([(1, length(entries))])
        _set_sum!(context.constraints, _SetTerm[prefixes; index], :eq, length(entries))
        arguments = (; entries, indices = [index], starts = (1,), condition = (; operator = :eq, target),
            matrix = false, value_form = true)
        push!(context.constraints, CoreConstraint(nothing, :element, arguments))
    end
    return target
end

function _set_cardinality_members!(expression, members, context)
    if expression isa ExpressionReference && haskey(members, expression.name)
        return members[expression.name]
    end
    expression isa ExpressionCall && expression.operator in (:union, :inter, :diff, :sdiff) ||
        throw(ArgumentError("XCSP3 cardinality objectives require set variables, unions, intersections or differences"))
    operands = [_set_cardinality_members!(operand, members, context) for operand in expression.operands]
    atoms = _set_universe(operands)
    context.charge(big(length(atoms)) * length(operands))
    function membership(atom)
        bits = _SetTerm[get(operand, atom, 0) for operand in operands]
        expression.operator === :union && return _set_any_match_bit!(context, bits)
        if expression.operator === :diff
            left, right = bits
            left == right && return 0
            return _set_pair_bit!(context, left, _set_pair_bit!(context, 1, right, true), false)
        end
        difference = expression.operator === :sdiff
        return foldl((x, y) -> _set_pair_bit!(context, x, y, difference), bits)
    end
    return Dict{_SetAtom,_SetTerm}(atom => membership(atom) for atom in atoms)
end

function _set_objective_view!(expression, sets, members, views, context)
    operand = only(expression.operands)
    operator = expression.operator
    variable, _ = get!(views, _expression_text(expression)) do
        if operator !== :card
            operand isa ExpressionReference && haskey(sets, operand.name) && sets[operand.name].kind === :set ||
                throw(ArgumentError("XCSP3 extremum objectives require a declared integer set"))
            return _lower_set_extremum!(context, members[operand.name], operator), expression
        end
        if operand isa ExpressionCall
            kinds = Dict(name => domain.kind for (name, domain) in sets)
            _set_expression_type(expression, kinds)
        end
        terms = collect(values(_set_cardinality_members!(operand, members, context)))
        context.charge(length(terms))
        target = context.fresh([(count(==(1), terms), length(terms))])
        _set_sum!(context.constraints, terms, :eq, target)
        return target, expression
    end
    return ExpressionReference(variable)
end

function _lower_set_objective_expression!(expression, sets, members, views, context)
    if expression isa ExpressionLiteral
        return expression
    elseif expression isa ExpressionReference
        haskey(sets, expression.name) &&
            throw(ArgumentError("XCSP3 set objective requires card on a set operand"))
        return expression
    end
    operator, operands = expression.operator, expression.operands
    operator === :card && return _set_objective_view!(expression, sets, members, views, context)
    (operator in (:add, :sub, :neg) ||
        operator === :mul && count(operand -> !(operand isa ExpressionLiteral), operands) <= 1) ||
        throw(ArgumentError("XCSP3 set objectives require an affine cardinality expression or direct extremum"))
    return ExpressionCall(operator, IntegerExpression[
        _lower_set_objective_expression!(operand, sets, members, views, context) for operand in operands
    ])
end

function _lower_set_objective(objective, layouts, sets, members, views, context)
    if !(objective isa Union{MinimizeObjective,MaximizeObjective} && objective.type === Expression)
        _objective_uses_names(objective, layouts, sets) || return objective
        throw(ArgumentError("XCSP3 set objectives require an affine cardinality expression or direct extremum"))
    end
    text = objective.expression
    any(name -> haskey(sets, name), _expression_reference_tokens(text)) || return objective
    tokens = _expression_tokens(text)
    expression, stop = _read_expression(tokens, 1, 1, _check_set_arity)
    stop == length(tokens) + 1 || throw(ArgumentError("trailing tokens in XCSP3 set objective"))
    lowered = if expression isa ExpressionCall && expression.operator in (:min, :max) &&
            length(expression.operands) == 1
        _set_objective_view!(expression, sets, members, views, context)
    else
        _lower_set_objective_expression!(expression, sets, members, views, context)
    end
    constructor = objective isa MinimizeObjective ? MinimizeObjective : MaximizeObjective
    return constructor(; id = objective.id, expression = _expression_text(lowered))
end

function _prepare_set_model(instance; max_variables, max_domain_values, max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    instance.type in ("CSP", "COP") && _has_set_model(instance) ||
        throw(ArgumentError("expected XCSP3 CSP or COP with set variables or index-set relations"))
    for budget in (max_variables, max_domain_values)
        _is_xcsp_integer(budget) && 0 <= budget <= typemax(Int) || throw(ArgumentError("invalid XCSP3 set budget"))
    end
    allunique(variable.id for variable in instance.variables) || throw(ArgumentError("duplicate XCSP3 variable declaration"))
    layouts = _solution_array_layouts(instance)
    set_variables = filter(_is_set_variable, instance.variables)
    variables = filter(!_is_set_variable, instance.variables)
    empty = Instance(; variables)
    set_data = _finite_set_domains(set_variables, layouts, max_variables, max_domain_values)
    integer_names, integer_domains = _integer_search_domains(empty, layouts, set_data.max_variables)
    sets = set_data.domains
    remaining_terms = max_domain_values
    function charge(count)
        count <= remaining_terms || throw(ArgumentError("XCSP3 set relation budget exceeded"))
        remaining_terms -= Int(count)
        return nothing
    end
    relations = _SetRelation[]
    numeric = AbstractConstraint[]
    source_context = (; layouts, sets, integers = integer_domains, charge, value_limit = max_domain_values,
        rows_left = Ref(_DEFAULT_RELAXED_ENTRIES), max_grammar_work)
    for constraint in instance.constraints
        relation = _prepare_set_relation(constraint, source_context)
        if isnothing(relation)
            push!(numeric, constraint)
        else
            push!(relations, relation)
        end
    end
    source = write_instance(instance; preserve_structure = false)
    prefix = "xcspSetMember"
    while occursin(prefix, source)
        prefix *= "X"
    end
    remaining_variables = max_variables - length(integer_names)
    constraints = copy(numeric)
    function fresh(domain = [(0, 1)])
        remaining_variables > 0 || throw(ArgumentError("XCSP3 encoded set variable budget exceeded"))
        remaining_variables -= 1
        name = string(prefix::String, length(variables) + 1)::String
        push!(variables, IntegerVariable(name, domain))
        return name
    end
    members = Dict{String,Dict{_SetAtom,_SetTerm}}()
    for name in set_data.names
        domain = sets[name]
        bits = Dict{_SetAtom,_SetTerm}(atom => 1 for atom in domain.required)
        for atom in domain.possible
            bits[atom] = fresh()
        end
        members[name] = bits
        domain.empty_domain && _set_sum!(constraints, _SetTerm[0], :eq, 1)
    end
    value_bits = Dict{Tuple{String,DomainInteger},String}()
    context = (; constraints, fresh, charge, value_bits)
    for relation in relations
        _lower_set_relation!(context, relation, members, integer_domains)
    end
    objective_views = Dict{String,Tuple{String,ExpressionCall}}()
    objectives = isnothing(instance.objectives) ? nothing : AbstractObjective[
        _lower_set_objective(objective, layouts, sets, members, objective_views, context) for objective in instance.objectives]
    model = Instance(; format = instance.format, type = instance.type, variables, constraints,
        objectives, annotations = instance.annotations)
    set_objectives = isempty(objective_views) ? nothing : _integer_objectives(model, layouts)
    return (; model, members, sets, relations, integer_names, integer_domains, numeric, objective_views, set_objectives)
end

@testitem "XCSP3 partitions preserve full and half reification" tags=[:sets, :set_partition_reification] begin
    declarations = """
        <var id="a" type="set"><required>1</required><possible>2</possible></var>
        <var id="b" type="set"><required>2</required><possible/></var>
        <var id="t" type="set"><required>1 2</required><possible/></var>
        """
    partition(marker) = """<partition $marker="flag"><list>a b</list><value>t</value></partition>"""
    for (marker, oracle) in (("reifiedBy", (==)), ("hreifiedFrom", (part, flag) -> !flag || part),
            ("hreifiedTo", (part, flag) -> !part || flag))
        source = parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables>$declarations<var id="flag">0..1</var></variables>
              <constraints>$(partition(marker))</constraints>
            </instance>
            """)
        for model in (source, parse_instance(write_instance(source; preserve_structure=false)),
                parse_instance_json(write_instance_json(source; preserve_structure=false)))
            for part in (false, true), flag in (false, true)
                assignment = Dict("a" => (part ? Set([1]) : Set([1, 2])), "b" => Set([2]),
                    "t" => Set([1, 2]), "flag" => Int(flag))
                @test verify_set_solution(model, assignment) == oracle(part, flag)
            end
            @test verify_set_solution(model, solve_set(model; time_limit_sec=60).assignment)
        end
    end
    nested = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables>$declarations<var id="flag">0</var></variables>
          <constraints><not>$(partition("reifiedBy"))</not></constraints>
        </instance>
        """)
    @test solve_set(nested; time_limit_sec=60).assignment["a"] == Set([1])
end

@testitem "XCSP3 nested set logic preserves source truth and transport" tags=[:sets, :set_logic] begin
    declarations = """
        <var id="a" type="set"><required>1</required><possible>2</possible></var>
        <var id="b" type="set"><required>2</required><possible/></var>
        <var id="t" type="set"><required>1 2</required><possible/></var>
        """
    partition = "<partition><list>a b</list><value>t</value></partition>"
    numeric = "<intension>eq(flag,1)</intension>"
    form(body; variables=declarations, flag="0..1") = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables>$variables<var id="flag">$flag</var></variables>
          <constraints>$body</constraints>
        </instance>
        """)
    for (body, oracle) in (
            ("<and>$partition$numeric</and>", (&)),
            ("<or>$partition$numeric</or>", (|)),
            ("<not>$partition</not>", (part, flag) -> !part),
            ("<xor><not>$partition</not>$numeric</xor>", (part, flag) -> !part != flag),
            ("<iff>$partition$numeric</iff>", (==)),
            ("<ifThen>$partition$numeric</ifThen>", (part, flag) -> !part || flag),
            ("<ifThenElse>$partition$numeric<not>$numeric</not></ifThenElse>", (==)),
            ("<not reifiedBy=\"flag\">$partition</not>", (part, flag) -> !part == flag))
        source = form(body)
        for model in (source, parse_instance(write_instance(source; preserve_structure=false)),
                parse_instance_json(write_instance_json(source; preserve_structure=false)))
            for part in (false, true), flag in (false, true)
                assignment = Dict("a" => (part ? Set([1]) : Set([1, 2])), "b" => Set([2]),
                    "t" => Set([1, 2]), "flag" => Int(flag))
                @test verify_set_solution(model, assignment) == oracle(part, flag)
            end
            solved = solve_set(model; time_limit_sec=60)
            @test verify_set_solution(model, solved.assignment)
        end
    end
    cardinality = "<intension>eq(card(a),2)</intension>"
    model = form("<and><not>$partition</not>$cardinality</and>"; flag="0")
    @test solve_set(model; time_limit_sec=60).assignment["a"] == Set([1, 2])
    count = "<count><list>a b</list><values>t</values><condition>(eq,flag)</condition></count>"
    model = form("<and><not>$partition</not>$count</and>"; flag="1")
    @test solve_set(model; time_limit_sec=60).assignment["a"] == Set([1, 2])
    large = form("<not>$cardinality</not>";
        variables="<var id=\"a\" type=\"set\"><possible>1..8</possible></var>", flag="0")
    @test_throws r"set relation budget" solve_set(large; max_domain_values=16, time_limit_sec=60)
end

@testitem "XCSP3 set extremum objectives certify source optima" tags=[:sets, :set_extremum_objective] begin
    boundary = big(typemax(Int)) + 1
    for (sense, operator, optimum) in (
            ("minimize", "min", -2), ("maximize", "min", boundary),
            ("minimize", "max", -2), ("maximize", "max", boundary))
        xml = """
            <instance format="XCSP3" type="COP">
              <variables><var id="s" type="set"><possible>-2 0 $boundary</possible></var></variables>
              <constraints/>
              <objectives><$sense id="extreme">$operator(s)</$sense></objectives>
            </instance>
            """
        source = parse_instance(xml)
        for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
                parse_instance_json(write_instance_json(source)))
            solved = solve_set(model; max_assignments=10000, time_limit_sec=60)
            @test solved.optimality_proven && solved.objective_value == optimum
            @test verify_set_solution(model, solved.assignment; objective_value=optimum,
                require_optimality=true, time_limit_sec=60)
            @test !verify_set_solution(model, solved.assignment; objective_value=optimum + 1)
            @test !verify_set_solution(model, Dict("s" => Set{Int}()))
            @test verify_set_solution(model, Dict("s" => Set([0])); objective_value=0)
            @test !verify_set_solution(model, Dict("s" => Set([0])); objective_value=0,
                require_optimality=true, time_limit_sec=60)
        end
        empty_model = parse_instance(replace(xml, "<possible>-2 0 $boundary</possible>" => "<possible/>"))
        @test solve_set(empty_model; time_limit_sec=60).infeasibility_proven
        symbolic_model = parse_instance(replace(xml, "type=\"set\"" => "type=\"symbolic set\"",
            "<possible>-2 0 $boundary</possible>" => "<possible>blue red</possible>"))
        @test_throws ArgumentError solve_set(symbolic_model; time_limit_sec=60)
    end
end

@testitem "XCSP3 set cardinality objectives certify source optima" tags=[:sets, :set_cardinality_objective] begin
    for (sense, domain, best, alternative) in (
            ("maximize", "<required>1</required><possible>2 3</possible>", Set([1, 2, 3]), Set([1, 2])),
            ("minimize", "<required>1</required><possible>2 3</possible>", Set([1]), Set([1, 2])),
            ("maximize", "<possible/>", Set{Int}(), nothing))
        xml = """
            <instance format="XCSP3" type="COP">
              <variables><var id="s" type="set">$domain</var></variables>
              <constraints/>
              <objectives><$sense id="size">card(s)</$sense></objectives>
            </instance>
            """
        source = parse_instance(xml)
        expected = Dict("s" => best)
        for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
                parse_instance_json(write_instance_json(source)))
            solved = solve_set(model; time_limit_sec = 60)
            @test solved.optimality_proven && solved.objective_value == length(best)
            @test solved.assignment == expected
            @test verify_set_solution(model, expected; objective_value = length(best),
                require_optimality = true, time_limit_sec = 60)
            @test !verify_set_solution(model, expected; objective_value = length(best) + 1)
            @test !verify_set_solution(model, expected; require_optimality = true, time_limit_sec = 0)
            if !isnothing(alternative)
                worse = Dict("s" => alternative)
                @test verify_set_solution(model, worse; objective_value = length(alternative))
                @test !verify_set_solution(model, worse; objective_value = length(alternative),
                    require_optimality = true, time_limit_sec = 60)
            end
        end
        unsupported = parse_instance(replace(xml, "card(s)" => "card(hull(s))"))
        @test_throws ArgumentError solve_set(unsupported; time_limit_sec = 60)
    end
end

@testitem "XCSP3 affine cardinality objectives certify source optima" tags=[:sets, :set_affine_cardinality_objective] begin
    for (sense, best, cost, worse, worse_cost) in (
            ("maximize", Dict("s" => Set([1, 2]), "t" => Set{String}(), "x" => 0), 7,
                Dict("s" => Set([1]), "t" => Set(["red"]), "x" => 1), 3),
            ("minimize", Dict("s" => Set([1]), "t" => Set(["red"]), "x" => 1), 3,
                Dict("s" => Set([1, 2]), "t" => Set{String}(), "x" => 0), 7))
        xml = """
            <instance format="XCSP3" type="COP">
              <variables>
                <var id="s" type="set"><required>1</required><possible>2</possible></var>
                <var id="t" type="symbolic set"><possible>red</possible></var>
                <var id="x">0..1</var>
              </variables>
              <constraints/>
              <objectives><$sense id="cost">add(sub(mul(2,card(s)),card(t)),neg(x),3)</$sense></objectives>
            </instance>
            """
        source = parse_instance(xml)
        for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
                parse_instance_json(write_instance_json(source)))
            solved = solve_set(model; time_limit_sec = 60)
            @test solved.optimality_proven && solved.objective_value == cost
            @test solved.assignment == best
            @test verify_set_solution(model, best; objective_value = cost,
                require_optimality = true, time_limit_sec = 60)
            @test !verify_set_solution(model, best; objective_value = cost + 1)
            @test verify_set_solution(model, worse; objective_value = worse_cost)
            @test !verify_set_solution(model, worse; objective_value = worse_cost,
                require_optimality = true, time_limit_sec = 60)
        end
        unsupported = parse_instance(replace(xml, "sub(mul(2,card(s)),card(t))" => "mul(card(s),card(t))"))
        @test_throws ArgumentError solve_set(unsupported; time_limit_sec = 60)
    end
end

@testitem "XCSP3 set-algebra cardinality objectives certify source optima" tags=[:sets, :set_algebra_cardinality_objective] begin
    formula = "add(card(union(s,t)),card(diff(s,t)),card(sdiff(s,t)),neg(card(inter(s,t))))"
    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="s" type="set"><required>1</required><possible>2</possible></var>
            <var id="t" type="set"><required>2</required><possible>3</possible></var>
          </variables>
          <constraints/>
          <objectives><maximize>$formula</maximize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    best = Dict("s" => Set([1]), "t" => Set([2, 3]))
    for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
            parse_instance_json(write_instance_json(source)))
        solved = solve_set(model; time_limit_sec = 60)
        @test solved.optimality_proven && solved.objective_value == 7
        @test solved.assignment == best
        for (s, t, score) in (([1], [2], 5), ([1], [2, 3], 7), ([1, 2], [2], 3), ([1, 2], [2, 3], 5))
            assignment = Dict("s" => Set(s), "t" => Set(t))
            @test verify_set_solution(model, assignment; objective_value = score)
            @test !verify_set_solution(model, assignment; objective_value = score + 1)
            @test verify_set_solution(model, assignment; objective_value = score,
                require_optimality = true, time_limit_sec = 60) == (score == 7)
        end
    end
    mixed = parse_instance(replace(xml, """id="t" type="set"><required>2</required><possible>3""" =>
        """id="t" type="symbolic set"><required>red</required><possible>blue"""))
    @test_throws ArgumentError solve_set(mixed; time_limit_sec = 60)
end

@testitem "XCSP3 projected set witnesses distinguish unused and required variables" tags=[:sets, :set_projected_witness] begin
    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="s" type="set"><required>1</required><possible>2</possible></var>
            <var id="spare" type="symbolic set"><possible>red</possible></var>
            <var id="flag">0..1</var><var id="score">0..1</var>
            <array id="padding" size="[2]" startIndex="5">0..1</array>
          </variables>
          <constraints>
            <intension reifiedBy="flag">in(2,s)</intension>
          </constraints>
          <objectives><maximize>add(card(s),score)</maximize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    partial = Dict{String,Any}("s" => Set([1, 2]), "flag" => 1, "score" => 1)
    witness = """
        <instantiation type="optimum" cost="3">
          <list>s flag score spare</list><values>{1,2} 1 1 *</values>
        </instantiation>
        """
    for model in (source, parse_instance_json(write_instance_json(source)))
        @test verify_set_solution(model, partial; objective_value = 3, require_optimality = true,
            max_assignments = 16, time_limit_sec = 60)
        @test !verify_set_solution(model, partial; objective_value = 3, require_optimality = true,
            max_assignments = 15, time_limit_sec = 60)
        @test verify_set_solution(model, merge(partial, Dict("spare" => nothing, "padding[5]" => nothing)))
        @test !verify_set_solution(model, merge(partial, Dict("spare" => Set(["blue"]))))
        @test !verify_set_solution(model, merge(partial, Dict("padding[5]" => 2)))
        @test !verify_set_solution(model, merge(partial, Dict("padding[4]" => nothing)))
        @test !verify_set_solution(model, merge(partial, Dict("score" => 0));
            objective_value = 2, require_optimality = true, time_limit_sec = 60)
        for used in keys(partial)
            @test !verify_set_solution(model, merge(partial, Dict(used => nothing)))
        end
        decoded = parse_solution(witness; instance = model)
        replay = parse_solution(write_solution(decoded); instance = model)
        @test solution_assignment(replay) == partial
        @test verify_solution(model, replay) ==
            (; feasible = true, objective_value = 3, cost_matches = true, optimality = :unverified)
        @test verify_solution(model, replay; require_optimality = true,
            max_assignments = 16, time_limit_sec = 60).optimality === :proven
        @test verify_solution(model, replay; require_optimality = true,
            max_assignments = 15, time_limit_sec = 60).optimality === :budget_exceeded
        inaccurate = parse_solution(replace(witness, "cost=\"3\"" => "cost=\"4\""); instance = model)
        @test !verify_solution(model, inaccurate).cost_matches
    end
    conditional = parse_instance(replace(xml, "</constraints>" =>
        "<intension>eq(if(eq(score,1),0,padding[5]),0)</intension></constraints>"))
    @test !verify_set_solution(conditional, partial)
    @test verify_set_solution(conditional, merge(partial, Dict("padding[5]" => 1)))
    symbolic = parse_instance(replace(xml, "</constraints>" =>
        "<or><intension>eq(card(spare),1)</intension><intension>eq(padding[6],1)</intension></or></constraints>"))
    @test !verify_set_solution(symbolic, merge(partial, Dict("padding[6]" => 1)))
    @test !verify_set_solution(symbolic, merge(partial, Dict("spare" => Set(["red"]))))
    @test verify_set_solution(symbolic, merge(partial, Dict("padding[6]" => 0, "spare" => Set(["red"]))))
    empty = parse_instance(replace(xml, "<possible>red</possible>" => ""))
    @test !verify_set_solution(empty, partial)
end

@testitem "XCSP3 set channels retain source offsets during exchange" tags=[:sets, :solver] begin
    entry = coverage_entry(:channel, :singleton_integer_set_channel)
    @test entry.verify_assignment && :finite_set_membership in entry.execution_profiles
    source = """
    <instance format="XCSP3" type="CSP"><variables>
      <var id="x">-1..1</var>
      <var id="s" type="set"><required>-3</required><possible>0</possible></var>
      <var id="a">0</var><var id="b">1</var>
    </variables><constraints>
      <group><channel><list startIndex="-3">%0</list><list startIndex="-1">%1</list></channel><args>x s</args></group>
      <channel><list>a b</list></channel>
    </constraints></instance>
    """
    model = parse_instance(source)
    @test hasproperty(first(parse_core_constraints(source)).arguments, :element)
    @test hasproperty(last(model.constraints).arguments, :list)
    @test hasproperty(first(model.constraints).arguments, :element)
    replay = parse_instance_json(write_instance_json(model; preserve_structure = false))
    expected = Dict("x" => -1, "s" => Set([-3]), "a" => 0, "b" => 1)
    @test verify_set_solution(replay, expected)
    @test !verify_set_solution(replay, merge(expected, Dict("x" => 1)))
    @test !verify_set_solution(replay, merge(expected, Dict("s" => Set([-3,0]))))
    @test solve_set(replay; time_limit_sec = 60).assignment == expected
end

@testitem "XCSP3 set element and precedence preserve their source witnesses" tags=[:sets, :solver] begin
    for (family, variant) in ((:element, :indexed_set_literal), (:precedence, :set_first_occurrence_covered))
        entry = coverage_entry(family, variant)
        @test entry.verify_assignment && :finite_set_membership in entry.execution_profiles
    end
    xml = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="a" type="set"><required>0</required><possible/></var>
          <var id="b" type="set"><required>1</required><possible/></var>
          <var id="c" type="set"><required>2</required><possible/></var>
          <var id="i">4..9</var>
        </variables><constraints>
          <element><list startIndex="5">a b c</list><index>i</index><value>set(1)</value></element>
          <precedence><list>a b c</list><values covered="true">0 1 2</values></precedence>
        </constraints></instance>
        """
    model = parse_instance_json(write_instance_json(parse_instance(xml); preserve_structure = false))
    expected = Dict("a" => Set([0]), "b" => Set([1]), "c" => Set([2]), "i" => 6)
    @test verify_set_solution(model, expected)
    @test !verify_set_solution(model, merge(expected, Dict("i" => 7)))
    @test solve_set(model; time_limit_sec = 60).assignment == expected
    wrong = parse_instance(replace(xml, "<required>0</required>" => "<required>0..1</required>"))
    @test solve_set(wrong; time_limit_sec = 60).infeasibility_proven
end

@testitem "XCSP3 source set sums and counts verify exact set membership" tags=[:sets, :solver] begin
    for (family, variant) in ((:sum, :set_shifted_coefficients), (:count, :integer_set_literal_targets))
        entry = coverage_entry(family, variant)
        @test entry.verify_assignment && :finite_set_membership in entry.execution_profiles
    end
    xml = """
        <instance format="XCSP3" type="CSP">
          <variables>
            <var id="a" type="set"><required>-1 0 3</required><possible/></var>
            <var id="b" type="set"><required>1</required><possible>0</possible></var>
            <var id="k">3</var>
          </variables>
          <constraints>
            <sum><index>a</index><coeffs startIndex="-1">-4 7</coeffs><condition>(eq,k)</condition></sum>
            <count><list>a b</list><values>{-1,0,3} set(1)</values><condition>(eq,2)</condition></count>
          </constraints>
        </instance>
        """
    instance = parse_instance(xml)
    replay = parse_instance_json(write_instance_json(instance; preserve_structure = false))
    expected = Dict("a" => Set([-1,0,3]), "b" => Set([1]), "k" => 3)
    @test verify_set_solution(replay, expected)
    @test !verify_set_solution(replay, merge(expected, Dict("b" => Set([0,1]))))
    @test solve_set(replay; time_limit_sec = 60).assignment == expected
    wrong_index = parse_instance(replace(xml, "startIndex=\"-1\"" => "startIndex=\"0\""))
    @test solve_set(wrong_index; time_limit_sec = 60).infeasibility_proven
    @test_throws ArgumentError solve_set(parse_instance(replace(xml, "{-1,0,3} set(1)" => "a set(1)")); time_limit_sec = 60)

    fixed = replace(xml, "<possible>0</possible>" => "<possible/>")
    for (original, value) in (("(eq,k)", 3), ("(eq,2)", 2))
        for (condition, feasible) in (
                ("(in,$value..+infinity)", true),
                ("(in,$(value+1)..+infinity)", false),
                ("(in,-infinity..$value)", true),
                ("(in,-infinity..$(value-1))", false),
                ("(notin,$(value+1)..+infinity)", true),
                ("(notin,$value..+infinity)", false),
                ("(notin,-infinity..$(value-1))", true),
                ("(notin,-infinity..$value)", false),
                ("(in,-infinity..+infinity)", true),
                ("(notin,-infinity..+infinity)", false))
            source = parse_instance(replace(fixed, original => condition))
            xml_replay = parse_instance(write_instance(source; preserve_structure = false))
            json_replay = parse_instance_json(write_instance_json(source; preserve_structure = false))
            for model in (source, xml_replay, json_replay)
                @test verify_set_solution(model, expected) == feasible
                result = solve_set(model; time_limit_sec = 60)
                @test result.status === (feasible ? :feasible : :infeasible)
                @test feasible ? result.assignment == expected : result.infeasibility_proven
            end
        end
        malformed = parse_instance(replace(fixed, original => "(in,3..2)"))
        @test_throws ArgumentError solve_set(malformed; time_limit_sec = 60)
    end
end

@testitem "XCSP3 set domains, partitions and pairwise intersections" tags=[:sets, :solver] begin
    using XCSP3

    for (family, variant) in ((:set_variables, :integer_bounds), (:set_variables, :mixed_array_domains),
            (:partition, :set_target), (:ordered, :set_inclusion), (:all_intersecting, :set_disjoint),
            (:all_intersecting, :set_cardinality_comparison))
        entry = coverage_entry(family, variant)
        @test entry.verify_assignment && :finite_set_membership in entry.execution_profiles
    end
    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <array id="a" type="set" size="[2]" startIndex="2">
              <domain for="a[2]"><required>-2</required><possible>0..1</possible></domain>
              <domain for="others"><required>2</required><possible>0..1</possible></domain>
            </array>
            <var id="target" type="set"><required>-2 0..2</required><possible/></var>
            <var id="r" type="set"><required>0</required><possible>1</possible></var>
            <var id="k">0..2</var>
          </variables>
          <constraints>
            <partition><list>a[]</list><value>target</value></partition>
            <ordered><list>a[2] target</list><operator>subset</operator></ordered>
            <allIntersecting case="disjoint">a[]</allIntersecting>
            <allIntersecting><list>a[2] r</list><condition>(eq,k)</condition></allIntersecting>
          </constraints>
          <objectives><maximize>k</maximize></objectives>
        </instance>
        """
    expected = Dict("a[2]" => Set([-2, 0, 1]), "a[3]" => Set([2]), "target" => Set([-2, 0, 1, 2]),
        "r" => Set([0, 1]), "k" => 2)
    original = parse_instance(xml)
    regenerated = write_instance(original; preserve_structure = false)
    model = parse_instance(regenerated)
    @test write_instance(model; preserve_structure = false) == regenerated
    result = solve_set(model; time_limit_sec = 60)
    @test result.status === :optimal && result.optimality_proven
    @test result.objective_value == 2 && result.assignment == expected
    @test verify_set_solution(model, expected)
    vector = parse_instance(replace(xml, "</objectives>" => "<minimize>k</minimize></objectives>"))
    solved = solve_set(vector; time_limit_sec=60)
    @test solved.pareto_proven && solved.objective_combination === :pareto && solved.objective_value == [2, 2]
    @test verify_set_solution(vector, solved.assignment)
    @test !verify_set_solution(model, merge(expected, Dict("a[3]" => Set([1,2]))))
    @test !verify_set_solution(model, merge(expected, Dict("r" => Set([0]))))
    @test !verify_set_solution(model, merge(expected, Dict("r" => Set([0,1,2]))))
    @test !verify_set_solution(model, merge(expected, Dict("a[2]" => Set([0,1]))))
    @test solve_set(model; max_assignments = 1, time_limit_sec = 60).status === :assignment_limit
    @test_throws ArgumentError solve_set(model; max_domain_values = 5)
    @test_throws ArgumentError solve_set(model; max_variables = 5)
    @test_throws ArgumentError solve_set(parse_instance(replace(xml, "<required>2" => "<required>1")))
    overlapping_entry = coverage_entry(:all_intersecting, :set_overlapping)
    @test overlapping_entry.verify_assignment && :finite_set_membership in overlapping_entry.execution_profiles
    impossible = parse_instance(replace(xml, "case=\"disjoint\"" => "case=\"overlapping\""))
    @test solve_set(impossible; time_limit_sec = 60).infeasibility_proven
    interval_entry = coverage_entry(:all_intersecting, :set_cardinality_interval)
    @test interval_entry.verify_assignment && :finite_set_membership in interval_entry.execution_profiles
    interval = parse_instance(replace(xml, "(eq,k)" => "(in,2..2)"))
    @test solve_set(interval; time_limit_sec = 60).assignment == expected

    for (family, variant) in ((:set_variables, :symbolic_bounds), (:set_variables, :domain_alias),
            (:all_equal, :set_list), (:all_different, :set_list))
        entry = coverage_entry(family, variant)
        @test entry.verify_assignment && :finite_set_membership in entry.execution_profiles
    end
    symbolic = """
        <instance format="XCSP3" type="CSP">
          <variables><var id="x" type="symbolic set"><required>alpha</required><possible>beta</possible></var>
            <var id="y" type="symbolic set" as="x"/>
            <var id="z" type="symbolic set"><required>alpha beta</required><possible/></var>
            <var id="e" type="symbolic set"><possible/></var></variables>
          <constraints><allEqual>x z</allEqual><allDifferent>x y</allDifferent>
            <ordered><list>e y x</list><operator>subset</operator></ordered></constraints>
        </instance>
        """
    source = parse_instance(symbolic)
    result = solve_set(source; time_limit_sec = 60)
    @test result.assignment == Dict("x" => Set(["alpha", "beta"]), "y" => Set(["alpha"]),
        "z" => Set(["alpha", "beta"]), "e" => Set{String}())
    @test verify_set_solution(source, result.assignment)
    empty_entry = coverage_entry(:set_variables, :empty_domain)
    @test empty_entry.verify_assignment && :finite_set_membership in empty_entry.execution_profiles
    @test solve_set(parse_instance(replace(symbolic, "<var id=\"e\" type=\"symbolic set\"><possible/></var>" =>
        "<var id=\"e\" type=\"symbolic set\"/>")); time_limit_sec = 60).infeasibility_proven
end

@testitem "XCSP3 constructs range and roots from Julia declarations" tags=[:full, :generation] begin
    import XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text=""; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    function declare_set(name, required, possible)
        element = CoreElement("var", Dict("id" => name, "type" => "set"), "",
            [leaf("required", required), leaf("possible", possible)])
        return GenericVariable(name, :set, element)
    end
    numeric = [IntegerVariable("x", [-2]), IntegerVariable("y", [-2, 5])]
    index_variable = declare_set("indices", "-1", "0 99")
    image_variable = declare_set("images", "-2", "5")
    function authored(family, start, index, image, variables)
        tag = string(family)
        children = [leaf("list", "x y"; attributes=Dict("startIndex" => string(start))),
            leaf("index", index), leaf("image", image)]
        element = CoreElement(tag, Dict{String,String}(), "", children)
        constraint = GenericConstraint(nothing, tag, family, element)
        return Instance(; type = "CSP", variables, constraints = [constraint])
    end
    read_back(model) = parse_instance(write_instance(model; preserve_structure=false))
    function prepared_relation(model)
        prepared = XCSP3._prepare_set_model(model; max_variables=64, max_domain_values=256)
        relation = only(prepared.relations)
        return (; relation.kind, relation.list, relation.parameter)
    end

    expected = Dict{String,Any}("x" => -2, "y" => 5)
    for family in (:range, :roots), variable_index in (false, true), variable_image in (false, true)
        variables = AbstractVariable[numeric...]
        assignment = copy(expected)
        literal_indices = family === :range ? Set([-1, 99]) : Set([-1])
        index = family === :range ? "{-1,99}" : "{-1}"
        image = "{-2}"
        if variable_index
            push!(variables, index_variable)
            index = "indices"
            assignment["indices"] = Set([-1])
        end
        if variable_image
            push!(variables, image_variable)
            image = "images"
            assignment["images"] = Set([-2])
        end
        source = authored(family, -1, index, image, variables)
        xml = write_instance(source; preserve_structure=false)
        @test occursin("<list startIndex=\"-1\">x y</list><index>$index</index><image>$image</image>", xml)
        generated = parse_instance(xml)
        parameter = (start = -1, indices = variable_index ? index : literal_indices,
            images = variable_image ? image : Set([-2]))
        @test prepared_relation(source) == prepared_relation(generated) ==
            (; kind = family, list = ["x", "y"], parameter)
        @test verify_set_solution(generated, assignment)
        variable_index && @test !verify_set_solution(generated, merge(assignment, Dict("indices" => Set([-1, 0]))))
        variable_image && @test !verify_set_solution(generated, merge(assignment, Dict("images" => Set([-2, 5]))))
        bad_index = variable_index ? "missing" : "{-1,}"
        bad_image = variable_image ? "x" : "{-2,bad}"
        @test_throws ArgumentError prepared_relation(read_back(authored(family, -1, bad_index, image, variables)))
        @test_throws ArgumentError prepared_relation(read_back(authored(family, -1, index, bad_image, variables)))
    end

    start = big(typemax(Int)) + 1
    for family in (:range, :roots), (indices, images) in (
            ("{}", "{}"), ("{$start,$(start+1)}", "{-2,5}"))
        xml = write_instance(authored(family, start, indices, images, numeric); preserve_structure=false)
        @test occursin("startIndex=\"$start\"", xml)
        model = parse_instance(xml)
        @test prepared_relation(model).parameter.start == start
        @test verify_set_solution(model, expected)
        wrong_index = read_back(authored(family, start, "{$start}", images, numeric))
        @test !verify_set_solution(wrong_index, expected)
        @test_throws ArgumentError prepared_relation(read_back(authored(family, "invalid", indices, images, numeric)))
    end
end

@testitem "XCSP3 constructs native set relations from Julia declarations" tags=[:full, :generation] begin
    import XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text="") = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    function declare(name, required)
        element = CoreElement("var", Dict("id" => name, "type" => "set"), "",
            [leaf("required", required), leaf("possible")])
        return GenericVariable(name, :set, element)
    end
    variables = AbstractVariable[declare("a", "1"), declare("b", "2"), declare("target", "1 2"),
        IntegerVariable("k", [1])]
    function authored(kind, tag, children)
        element = CoreElement(tag, Dict{String,String}(), "", collect(children))
        constraint = kind in (:partition, :all_intersecting) ?
            GenericConstraint(nothing, tag, kind, element) : CoreConstraint(nothing, kind, (; element))
        return Instance(; type = "CSP", variables, constraints = [constraint])
    end
    function relation(model)
        prepared = XCSP3._prepare_set_model(model; max_variables=64, max_domain_values=256)
        rule = only(prepared.relations)
        return (; rule.kind, rule.list, rule.parameter)
    end

    disjoint = leaf("list", "a b")
    inclusion = leaf("list", "a target")
    witness = Dict("a" => Set([1]), "b" => Set([2]), "target" => Set([1, 2]), "k" => 1)
    cases = (
        (:ordered, "ordered", (inclusion, leaf("operator", "subset")), (inclusion, leaf("operator", "le")),
            ["a", "target"], :subset, "<operator>subset</operator>"),
        (:partition, "partition", (disjoint, leaf("value", "target")), (disjoint, leaf("value", "k")),
            ["a", "b"], "target", "<value>target</value>"),
        (:all_different, "allDifferent", (disjoint,), (leaf("list", "a"),),
            ["a", "b"], nothing, "<allDifferent><list>a b</list></allDifferent>"),
        (:all_intersecting, "allIntersecting",
            (inclusion, leaf("condition", "(eq,k)")), (inclusion, leaf("condition", "(eq,target)")),
            ["a", "target"], (operator = :eq, target = "k"), "<condition>(eq,k)</condition>"),
    )
    for (kind, tag, children, malformed, expected_list, parameter, fragment) in cases
        source = authored(kind, tag, children)
        xml = write_instance(source; preserve_structure=false)
        @test occursin(fragment, xml)
        generated = parse_instance(xml)
        @test relation(generated) == relation(source) == (; kind, list = expected_list, parameter)
        @test verify_set_solution(generated, witness)
        @test_throws ArgumentError relation(authored(kind, tag, malformed))
    end
end

@testitem "XCSP3 constructs indicator and bounds set orders from Julia declarations" tags=[:full, :generation] begin
    leaf(tag, text="") = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    function declare(name, value)
        element = CoreElement("var", Dict("id" => name, "type" => "set"), "",
            [leaf("required", string(value)), leaf("possible")])
        return GenericVariable(name, :set, element)
    end
    variables = [declare(name, value) for (value, name) in enumerate(("a", "b", "c"))]
    function authored(order, lists, operator)
        attributes = Dict("order" => order)
        children = [leaf("list", scope) for scope in lists]
        push!(children, leaf("operator", operator))
        element = CoreElement("ordered", attributes, "", children)
        constraint = CoreConstraint(nothing, :ordered, (; element), attributes)
        return Instance(; type = "CSP", variables, constraints = [constraint])
    end
    function relation(model)
        prepared = XCSP3._prepare_set_model(model; max_variables=64, max_domain_values=256)
        rule = only(prepared.relations)
        return (; rule.kind, rule.list, rule.parameter)
    end

    witness = Dict("a" => Set([1]), "b" => Set([2]), "c" => Set([3]))
    for (order, lists, invalid_lists, invalid_operator, kind, expected) in (
            ("ind", ["a b c"], ["a"], "lt", :set_ordered_indicator, :lt),
            ("ind", ["a b", "b c"], ["a b", "b missing"], "lt", :set_ordered_indicator_lists,
                (lists = [["a", "b"], ["b", "c"]], operator = :lt)),
            ("bnd", ["a b c"], ["a b c"], "eq", :set_ordered_bounds, :lt))
        source = authored(order, lists, "lt")
        xml = write_instance(source; preserve_structure=false)
        body = join("<list>$scope</list>" for scope in lists)
        @test occursin("<ordered order=\"$order\">$body<operator>lt</operator></ordered>", xml)
        generated = parse_instance(xml)
        @test relation(generated) == relation(source) == (; kind, list = ["a", "b", "c"], parameter = expected)
        @test verify_set_solution(generated, witness)
        @test_throws ArgumentError relation(authored(order, invalid_lists, invalid_operator))
    end
end

@testitem "XCSP3 indicator order on lists of sets" tags=[:full, :set_indicator_lists] begin
    expected = Dict("a" => Set{Int}(), "b" => Set([1]), "c" => Set([2]))
    for (lists, operator, feasible) in (
            (["a b", "a c", "a c b"], "lt", true),
            (["a b", "a c", "a c b"], "ge", false),
            (["a c b", "a c", "a b"], "gt", true),
            (["a b", "a c", "a c"], "le", true),
            (["a b", "a c", "a c"], "lt", false),
            (["b c", "c b"], "lt", true),
            (["b", "b a"], "gt", false))
        rows = join("<list>$row</list>" for row in lists)
        source = parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables>
                <var id="a" type="set"><possible/></var>
                <var id="b" type="set"><required>1</required><possible/></var>
                <var id="c" type="set"><required>2</required><possible/></var>
              </variables>
              <constraints><ordered order="ind">$rows<operator>$operator</operator></ordered></constraints>
            </instance>
            """)
        for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
                parse_instance_json(write_instance_json(source)))
            @test verify_set_solution(model, expected) == feasible
            @test solve_set(model; time_limit_sec = 60).infeasibility_proven == !feasible
        end
    end
end

@testitem "XCSP3 set indicator order" tags=[:full, :set_indicator] begin
    boundary = big(typemax(Int)) + 1
    values = (BigInt[], BigInt[-1], BigInt[-1, boundary], BigInt[boundary])
    for (operator, compare) in (("lt", <), ("le", <=), ("gt", >), ("ge", >=))
        for (i, left) in enumerate(values), (j, right) in enumerate(values)
            xml = """
                <instance format="XCSP3" type="CSP">
                  <variables>
                    <var id="a" type="set"><required>$(join(left, ' '))</required><possible/></var>
                    <var id="b" type="set"><required>$(join(right, ' '))</required><possible/></var>
                  </variables>
                  <constraints><ordered order="ind"><list>a b</list><operator>$operator</operator></ordered></constraints>
                </instance>
                """
            model = parse_instance(xml)
            expected = compare(i, j)
            @test verify_set_solution(model, Dict("a" => Set(left), "b" => Set(right))) == expected
            @test solve_set(model; time_limit_sec = 60).infeasibility_proven == !expected
        end
    end
end

@testitem "XCSP3 set order by bounds" tags=[:full, :set_bounds] begin
    boundary = big(typemax(Int)) + 1
    for (operator, allowed) in (("lt", false), ("le", true), ("ge", true), ("gt", false))
        xml = """
            <instance format="XCSP3" type="CSP">
              <variables>
                <var id="a" type="set"><required>-5 $boundary</required><possible/></var>
                <var id="b" type="set"><required>$boundary $(boundary+1)</required><possible/></var>
              </variables>
              <constraints><ordered order="bnd"><list>a b</list><operator>$operator</operator></ordered></constraints>
            </instance>
            """
        source = parse_instance(xml)
        expected = Dict("a" => Set([-5, boundary]), "b" => Set([boundary, boundary + 1]))
        for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
                parse_instance_json(write_instance_json(source)))
            @test verify_set_solution(model, expected) == allowed
            @test solve_set(model; time_limit_sec = 60).infeasibility_proven == !allowed
        end
        empty_left = parse_instance(replace(xml, "<required>-5 $boundary</required>" => ""))
        empty_right = parse_instance(replace(xml, "<required>$boundary $(boundary+1)</required>" => ""))
        @test solve_set(empty_left; time_limit_sec = 60).infeasibility_proven
        @test solve_set(empty_right; time_limit_sec = 60).infeasibility_proven
    end
end

@testitem "XCSP3 set comparison exceptions" tags=[:full, :set_exceptions] begin
    function fixture(tag, declarations, exceptions)
        return parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables>$declarations</variables>
              <constraints><$tag><list>a b c</list><except>$exceptions</except></$tag></constraints>
            </instance>
            """)
    end
    integers = """
        <var id="a" type="set"><required>1</required><possible/></var>
        <var id="b" type="set"><possible/></var>
        <var id="c" type="set"><required>1</required><possible>2</possible></var>
        """
    symbols = """
        <var id="a" type="symbolic set"><required>alpha</required><possible/></var>
        <var id="b" type="symbolic set"><required>beta</required><possible/></var>
        <var id="c" type="symbolic set"><required>alpha</required><possible>gamma</possible></var>
        """
    for (instance, expected, rejected) in (
            (fixture("allDifferent", integers, "{} {2}"), Dict("a" => Set([1]), "b" => Set{Int}(),
                "c" => Set([1, 2])), Set([1])),
            (fixture("allEqual", symbols, "{beta} {delta, epsilon}"), Dict("a" => Set(["alpha"]),
                "b" => Set(["beta"]), "c" => Set(["alpha"])), Set(["alpha", "gamma"])))
        for model in (instance, parse_instance(write_instance(instance; preserve_structure = false)),
                parse_instance_json(write_instance_json(instance)))
            @test solve_set(model; time_limit_sec = 60).assignment == expected
            @test verify_set_solution(model, expected)
            @test !verify_set_solution(model, merge(expected, Dict("c" => rejected)))
        end
    end
    repeated = replace(integers, "<possible>2</possible>" => "<possible/>")
    @test solve_set(fixture("allDifferent", repeated, "{1}"); time_limit_sec = 60).assignment ==
        Dict("a" => Set([1]), "b" => Set{Int}(), "c" => Set([1]))
    @test_throws ArgumentError solve_set(fixture("allDifferent", integers, ""))
end

function _project_set_assignment(plan, assignment)
    source = Dict{String,Any}(name => assignment[name] for name in plan.integer_names)
    for (name, members) in plan.members
        source[name] = Set(atom for (atom, bit) in members if (bit isa Int ? bit : assignment[bit]) == 1)
    end
    return source
end

function _verify_sets(plan, assignment; omitted = ())
    for (name, domain) in plan.sets
        domain.empty_domain && return false
        name in omitted && continue
        set = get(assignment, name, nothing)
        atom_matches = domain.kind === :set ? _is_xcsp_integer : value -> value isa AbstractString
        set isa AbstractSet && all(atom_matches, set) &&
            issubset(domain.required, set) && all(atom -> haskey(plan.members[name], atom), set) || return false
    end
    all(expression.operator === :card || !isempty(assignment[only(expression.operands).name])
        for (_, expression) in values(plan.objective_views)) ||
        return false
    return all(relation -> _satisfies_set_relation(relation, assignment), plan.relations)
end

_set_witness_scope!(scope, operand, domains) = _quantified_scope!(scope, operand, domains, identity)
_set_witness_scope!(scope, operand::_SetLogicalInteger, domains) =
    _set_witness_scope!(scope, operand.prepared, domains)

function _set_witness_scope!(scope, relation::_SetRelation, domains)
    _set_witness_scope!(scope, relation.list, domains)
    parameter = relation.parameter
    if relation.kind === :set_logic
        foreach(operand -> _set_witness_scope!(scope, operand, domains), parameter.operands)
    elseif relation.kind === :set_reified
        _set_witness_scope!(scope, parameter.predicate, domains)
    elseif relation.kind !== :set_intension
        _set_witness_scope!(scope, parameter, domains)
    end
    if parameter isa NamedTuple && hasproperty(parameter, :reification) && !isnothing(parameter.reification)
        _set_witness_scope!(scope, last(parameter.reification), domains)
    end
    return nothing
end

function _set_objective_score(evaluate, plan, assignment)
    isempty(plan.objective_views) && return evaluate(assignment)
    views = Dict(variable => _eval_set_expression(expression, assignment, 0)
        for (variable, expression) in values(plan.objective_views))
    return evaluate(merge(assignment, views))
end

function _verify_set_objective(plan, assignment, objective_value)
    isnothing(plan.set_objectives) && return true
    score = _set_objective_score(plan.set_objectives.evaluate, plan, assignment)
    return _integer_cost_matches(score, objective_value)
end

function _verify_set_assignment(instance, assignment, plan; max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    all(name -> haskey(plan.sets, name) || haskey(plan.integer_domains, name), keys(assignment)) || return false
    omitted = Set{String}(name for name in keys(plan.sets) if isnothing(get(assignment, name, nothing)))
    for name in plan.integer_names
        value = get(assignment, name, nothing)
        if isnothing(value) && !isempty(plan.integer_domains[name])
            push!(omitted, name)
            continue
        end
        _is_xcsp_integer(value) && _solution_domain_contains(plan.integer_domains[name], value) || return false
    end
    used = Set{String}()
    if !isempty(omitted)
        domains = merge(plan.sets, plan.integer_domains)
        foreach(relation -> _set_witness_scope!(used, relation, domains), plan.relations)
        for (_, expression) in values(plan.objective_views)
            _collect_set_references!(used, expression)
        end
        isdisjoint(used, omitted) || return false
        if !isnothing(plan.model.objectives)
            missing = Dict(name => plan.integer_domains[name] for name in omitted if haskey(plan.integer_domains, name))
            layouts = _solution_array_layouts(instance)
            any(objective -> _objective_uses_names(objective, layouts, missing), plan.model.objectives) && return false
        end
    end
    for constraint in plan.numeric
        prepared = _prepare_verifiable_constraint(constraint; max_grammar_work)
        validate_core_constraint(constraint)
        _validate_constraint_domains(prepared, plan.integer_domains)
        if !isempty(omitted)
            _set_witness_scope!(used, prepared, plan.integer_domains)
            isdisjoint(used, omitted) || return false
        end
        _verify_core_constraint(prepared, assignment, plan.integer_domains) || return false
    end
    return _verify_sets(plan, assignment; omitted)
end

"""
Verify an XCSP3 set assignment against the original domains and source relations.
An unused set or integer variable with a nonempty domain may be omitted or
assigned `nothing`.
An optional `objective_value` is checked against the source assignment. Set
`require_optimality=true` to search for a strictly better or Pareto-dominating
assignment within the given time and assignment budgets.
"""
function verify_set_solution(instance::Instance, assignment::AbstractDict;
    objective_value=nothing, require_optimality::Bool = false, max_assignments::Integer = 10000,
    max_variables::Integer = 10000, max_domain_values::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    plan = _prepare_set_model(instance; max_variables, max_domain_values, max_grammar_work)
    _verify_set_assignment(instance, assignment, plan; max_grammar_work) || return false
    isnothing(objective_value) && !require_optimality && return true
    (; evaluate, improves) = _integer_objectives(plan.model, _solution_array_layouts(plan.model))
    isnothing(evaluate) && return false
    score = _set_objective_score(evaluate, plan, assignment)
    isnothing(objective_value) || _integer_cost_matches(score, objective_value) || return false
    require_optimality || return true
    return _set_optimality(plan, assignment, evaluate, improves, score, started;
        max_assignments, time_limit_sec, max_variables, max_grammar_work) === :proven
end

function _set_optimality(plan, assignment, evaluate, improves, score, started;
    max_assignments, time_limit_sec, max_variables, max_grammar_work)
    (time_ns() - started) / 1e9 < time_limit_sec || return :budget_exceeded
    search = _prepare_integer_search(plan.model, max_variables; max_grammar_work)
    search_domains = copy(search.domains)
    # Omitted variables were checked for nonempty domains and no references.
    # The required atoms form a representative of every omitted set domain.
    for (name, members) in plan.members
        isnothing(get(assignment, name, nothing)) || continue
        for bit in values(members)
            bit isa String && (search_domains[bit] = DomainValue[0])
        end
    end
    for name in plan.integer_names
        isnothing(get(assignment, name, nothing)) || continue
        search_domains[name] = DomainValue[_search_first(search_domains[name], false)]
    end
    result = _search_integer(search, candidate -> improves(evaluate(candidate), score),
        started, max_assignments, time_limit_sec; find_first = true, search_domains)
    return _discrete_optimality_status(result, started, time_limit_sec)
end

"""Solve finite XCSP3 set relations through an exact membership model and return source sets."""
function solve_set(instance::Instance; max_assignments::Integer = 10000, max_variables::Integer = 10000,
    max_domain_values::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    !(time_limit_sec isa Bool) && isfinite(time_limit_sec) && time_limit_sec >= 0 ||
        throw(ArgumentError("invalid time budget"))
    plan = _prepare_set_model(instance; max_variables, max_domain_values, max_grammar_work)
    remaining = max(0, time_limit_sec - (time_ns() - started) / 1e9)
    result = solve_integer(plan.model; max_assignments, max_variables, time_limit_sec=remaining,
        max_grammar_work, check_hall=false, check_table_supports=false, check_language_paths=false,
        check_sum_congruence=false, check_difference_cycles=false, check_element_supports=false,
        check_unit_clauses=false, check_implication_cycles=false, check_count_supports=false,
        check_cumulative_load=false, check_no_overlap=false, check_bin_packing_capacity=false,
        check_knapsack_bound=false, check_circuit_cycles=false, check_all_equal_domains=false, check_precedence_prefix=false, check_channel_supports=false)
    isnothing(result.assignment) && return result
    assignment = _project_set_assignment(plan, result.assignment)
    _verify_sets(plan, assignment) || error("the integer model returned an inconsistent set projection")
    _verify_set_objective(plan, assignment, result.objective_value) ||
        error("the integer objective disagrees with the source set objective")
    return merge(result, (; assignment))
end
