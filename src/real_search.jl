_is_real_variable(variable) = variable isa GenericVariable && variable.kind === :real
_has_real_variables(instance) = any(_is_real_variable, instance.variables)

function _real_budget_error(status)
    resource = status === :variable_limit ? "variable" : "input row"
    throw(ArgumentError("XCSP3 real $resource budget exceeded"))
end

_real_budget_limit(status) = throw(_RealSearchLimit(status))

function _real_domain(element, available, on_limit)
    isempty(element.children) || throw(ArgumentError("invalid XCSP3 real domain"))
    domain = _real_intervals(element.text)
    length(domain) <= available || on_limit(:row_limit)
    return domain
end

function _real_domains(instance, layouts, max_variables, max_rows; check_time=Returns(nothing),
    on_limit=_real_budget_error)
    declarations = Dict{String,GenericVariable}()
    all_declarations = Dict(variable.id => (variable, position) for (position, variable) in enumerate(instance.variables))
    length(all_declarations) == length(instance.variables) || throw(ArgumentError("duplicate XCSP3 variable declaration"))
    integer_alias_sources = _alias_source_declarations(instance)
    names = String[]
    domains = Vector{_RealInterval}[]
    integer_domains = Dict{String,Domain}()
    function add(name, domain)
        max_rows -= length(domain)
        max_rows >= 0 || on_limit(:row_limit)
        push!(names, name)
        push!(domains, domain)
    end
    function add_integer(name, domain)
        _validate_search_domain(domain; allow_empty = true)
        intervals = [_RealInterval(lo, hi, false, false) for (lo, hi) in _domain_bounds.(domain)]
        add(name, intervals)
        integer_domains[name] = domain
    end
    for (position, variable) in enumerate(instance.variables)
        check_time()
        if !_is_real_variable(variable)
            source = _solution_domain_source(variable, all_declarations, position, integer_alias_sources)
            if source isa IntegerVariable || _is_concrete_generic_integer(source, "var")
                max_variables > 0 || on_limit(:variable_limit)
                domain = source isa IntegerVariable ? source.domain : _solution_integer_domain(source.element)
                domain isa Domain || throw(ArgumentError("XCSP3 mixed models require finite integer domains"))
                add_integer(variable.id, domain)
                max_variables -= 1
                continue
            end
            (source isa VariableArray || _is_concrete_generic_integer(source, "array")) ||
                throw(ArgumentError("XCSP3 real models require real or finite integer variables"))
            layout, original = layouts[variable.id], layouts[source.id]
            layout.dimensions == original.dimensions || throw(ArgumentError("integer array alias shape differs from its target"))
            cells = prod(big, layout.dimensions)
            cells <= max_variables || on_limit(:variable_limit)
            max_variables -= Int(cells)
            rules = _solution_array_domains(source, original)
            for indices in CartesianIndices(Tuple(layout.dimensions))
                check_time()
                offsets = Tuple(indices) .- 1
                source_indices = Base.Checked.checked_add.(Tuple(original.starts), offsets)
                domain = _solution_cell_domain(rules, source_indices, source.id)
                isnothing(domain) && continue
                domain isa Domain || throw(ArgumentError("XCSP3 mixed models require finite integer domains"))
                actual = Base.Checked.checked_add.(Tuple(layout.starts), offsets)
                add_integer(variable.id * join("[$i]" for i in actual), domain)
            end
            continue
        end
        id, element = variable.id, variable.element
        _symbolic_atom(id)
        array = element.tag == "array"
        allowed = array ? ("id", "type", "size", "startIndex", "as") : ("id", "type", "as")
        (array || element.tag == "var") && get(element.attributes, "id", nothing) == id &&
            get(element.attributes, "type", nothing) == "real" &&
            all(name -> name in allowed, keys(element.attributes)) || throw(ArgumentError("invalid real declaration"))
        source = variable
        if haskey(element.attributes, "as")
            source = get(declarations, element.attributes["as"], nothing)
            !isnothing(source) && source.element.tag == element.tag && !haskey(source.element.attributes, "as") &&
                isempty(element.text) && isempty(element.children) ||
                throw(ArgumentError("real alias $id requires an earlier matching concrete declaration"))
        end
        declarations[id] = variable
        if !array
            max_variables > 0 || on_limit(:variable_limit)
            max_variables -= 1
            add(id, _real_domain(source.element, max_rows, on_limit))
            continue
        end
        layout = get(layouts, id, nothing)
        original = get(layouts, source.id, nothing)
        !isnothing(layout) && !isnothing(original) && layout.dimensions == original.dimensions ||
            throw(ArgumentError("real array $id requires a matching shape"))
        cells = prod(big, layout.dimensions)
        cells <= max_variables || on_limit(:variable_limit)
        max_variables -= Int(cells)
        parse_domain(element, budget) = _real_domain(element, budget, on_limit)
        rules = _bounded_array_domains(parse_domain, length, Vector{_RealInterval}, source.element, source.id, original, max_rows)
        for indices in CartesianIndices(Tuple(layout.dimensions))
            check_time()
            offsets = Tuple(indices) .- 1
            source_indices = Base.Checked.checked_add.(Tuple(original.starts), offsets)
            domain = _solution_cell_domain(rules, source_indices, source.id)
            isnothing(domain) && continue
            actual = Base.Checked.checked_add.(Tuple(layout.starts), offsets)
            add(id * join("[$i]" for i in actual), domain)
        end
    end
    return names, domains, integer_domains
end

function _real_integer_points(intervals, limit; check_time=Returns(nothing), on_limit=_real_budget_error)
    points = _RealInterval[]
    for interval in intervals
        lo = interval.open_lower ? floor(BigInt, interval.lower) + 1 : ceil(BigInt, interval.lower)
        hi = interval.open_upper ? ceil(BigInt, interval.upper) - 1 : floor(BigInt, interval.upper)
        lo <= hi || continue
        hi - lo + 1 <= limit - length(points) || on_limit(:row_limit)
        for value in lo:hi
            check_time()
            push!(points, _RealInterval(value, value, false, false))
        end
    end
    return points
end

function _real_weighted_terms(list::AbstractString, coefficients, layouts, slots)
    expressions = occursin('(', list)
    operands = expressions ? _parse_real_expression.(_sum_tokens(list, layouts)) : _parsed_scalar_list(list, layouts)
    isnothing(operands) && throw(ArgumentError("real weighted terms require operands"))
    isempty(operands) && throw(ArgumentError("real weighted terms require operands"))
    weights = if isnothing(coefficients)
        fill(one(_RealNumber), length(operands))
    else
        tokens = expressions ? _expanded_tokens(coefficients, layouts; limit=length(operands)) : split(coefficients)
        _exact_real.(tokens)
    end
    length(weights) == length(operands) || throw(DimensionMismatch("real weighted terms need one coefficient per operand"))
    return [_real_scale(_affine_real(operand, slots), weight) for (operand, weight) in zip(operands, weights)]
end

_real_affine_sum(list, coefficients, layouts, slots) =
    reduce(_real_add, _real_weighted_terms(list, coefficients, layouts, slots))

function _real_condition_parts(text)
    condition = match(r"\A\(\s*(eq|ne|le|lt|ge|gt|in|notin)\s*,\s*(.+)\)\z"s, strip(text))
    isnothing(condition) && throw(ArgumentError("invalid XCSP3 real condition"))
    return Symbol(something(condition.captures[1])), strip(something(condition.captures[2]))
end

function _real_sum_arguments(element)
    children = element.children
    tags = [child.tag for child in children]
    tags in (["list", "condition"], ["list", "coeffs", "condition"]) && isempty(element.text) ||
        throw(ArgumentError("invalid XCSP3 real sum"))
    coefficients = length(children) == 3 ? children[2].text : nothing
    operator, target = _real_condition_parts(last(children).text)
    return first(children).text, coefficients, operator, target
end

function _real_variable_weighted_terms(list, coefficients, layouts)
    isnothing(coefficients) && return nothing
    all(token -> occursin(_REAL_LITERAL, token), split(coefficients)) && return nothing
    list isa AbstractString || throw(ArgumentError("real weighted terms require operands"))
    operands = occursin('(', list) ? _sum_tokens(list, layouts) : _parsed_scalar_list(list, layouts)
    isnothing(operands) && throw(ArgumentError("real weighted terms require operands"))
    isempty(operands) && throw(ArgumentError("real weighted terms require operands"))
    weights = _expanded_tokens(coefficients, layouts; limit=length(operands))
    any(_is_scalar_reference, weights) || return nothing
    length(weights) == length(operands) || throw(DimensionMismatch("real weighted terms need one coefficient per operand"))
    return operands, weights
end

_real_nonlinear_objective_type(source::Union{MinimizeObjective,MaximizeObjective}) =
    source.type === Minimum ? :min : source.type === Maximum ? :max :
    source.type === NValues ? :nvalues : nothing
function _real_nonlinear_objective_type(source::GenericObjective)
    type = get(source.element.attributes, "type", nothing)
    return type == "minimum" ? :min : type == "maximum" ? :max :
        type == "nValues" ? :nvalues : nothing
end

function _real_objective_lists(element)
    all(name -> name in ("id", "type"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in element.children] == ["list", "coeffs"] &&
        all(child -> isempty(child.children) && isempty(child.attributes), element.children) ||
        throw(ArgumentError("unsupported XCSP3 real specialized objective structure"))
    return element.children[1].text, element.children[2].text
end

_real_objective_terms(source::GenericObjective) = _real_objective_lists(source.element)
_real_objective_terms(source::Union{MinimizeObjective,MaximizeObjective}) =
    (join(_instance_reference.(source.variables), ' '),
        isempty(source.coefficients) ? nothing : join(source.coefficients, ' '))

_real_lex_objective(source::Union{MinimizeObjective,MaximizeObjective}) = source.type === Lex
_real_lex_objective(source::GenericObjective) = get(source.element.attributes, "type", nothing) == "lex"
_real_lex_objective(::AbstractObjective) = false

function _real_objective_combination(instance)
    combination = _objective_combination(instance)
    objectives = instance.objectives
    if !isnothing(objectives) && length(objectives) == 1 && _real_lex_objective(only(objectives))
        return :lexico
    end
    return combination
end

function _real_constraint_element(source)
    source isa CoreConstraint &&
        source.semantic in (:intension, :sum, :element, :count, :nvalues, :minimum, :maximum, :ordered, :all_distant, :lex, :no_overlap,
            :cumulative, :bin_packing, :knapsack, :all_equal, :all_different, :cardinality, :precedence, :extension,
            _DISPERSION_CONSTRAINTS..., :instantiation, :permutation, :flow, :sum_costs, :stretch, :all_incomparable,
            :regular, :mdd, :grammar, _ARG_EXTREMA...) ||
        throw(ArgumentError("unsupported XCSP3 constraint in the affine real profile"))
    if source.semantic === :cumulative && hasproperty(source.arguments, :lengths)
        all(_is_counting_atom, source.arguments.lengths) && all(_is_counting_atom, source.arguments.heights) ||
            throw(ArgumentError("XCSP3 real cumulative requires scalar integer or variable lengths and heights"))
    end
    element = _symbolic_constraint_element(source)
    get(element.attributes, "type", nothing) == "soft" && return element
    source.semantic in (:element, :no_overlap, :cumulative, :cardinality, :precedence, :extension, :permutation, :sum_costs, :bin_packing,
        :regular, :mdd, _ARG_EXTREMA...) &&
        return element
    all(name -> name in ("id", "class", _REIFICATION_ATTRIBUTES...), keys(element.attributes)) &&
        all(child -> isempty(child.children) && isempty(child.attributes), element.children) ||
        throw(ArgumentError("unsupported XCSP3 real constraint structure"))
    return element
end

function _real_instantiation_predicate(element, layouts, limit, on_limit)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] == ["list", "values"] &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("XCSP3 real instantiation requires a scalar list with values"))
    names = _parsed_scalar_list(first(children).text, layouts)
    isnothing(names) && throw(ArgumentError("XCSP3 real instantiation requires named operands"))
    length(names) <= limit || on_limit(:row_limit)
    values = _read_instantiation_values(_exact_real, Union{Nothing,_RealNumber}, last(children).text, length(names))
    _validate_instantiation_shape(names, values)
    all(!isnothing, values) || throw(ArgumentError("XCSP3 real instantiation requires a value for every operand"))
    comparisons = [_RealCall(:eq, [name, value]) for (name, value) in zip(names, values)]
    return length(comparisons) == 1 ? only(comparisons) : _RealCall(:and, comparisons)
end

function _real_extension_predicate(element, layouts, slots, limit, on_limit)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] in
            (["list", "supports"], ["list", "conflicts"]) &&
        all(child -> isempty(child.children) && all(==("id"), keys(child.attributes)), children) ||
        throw(ArgumentError("XCSP3 real extension requires a scalar list with supports or conflicts"))
    list, relation = children
    names = _parsed_scalar_list(list.text, layouts)
    names === nothing && throw(ArgumentError("XCSP3 real extension requires named operands"))
    !isempty(names) ||
        throw(ArgumentError("XCSP3 real extension requires named operands"))
    all(name -> haskey(slots, name), names) ||
        throw(ArgumentError("XCSP3 real extension references an undeclared variable"))
    function point(text)
        value = _parse_real_expression(text)
        value isa _RealNumber || throw(ArgumentError("XCSP3 real extension requires numeric points"))
        return value
    end
    cell(text) = strip(text) == "*" ? nothing : point(text)
    rows = if length(names) == 1
        [[point(token)] for token in split(relation.text)]
    else
        _table_rows(cell, Union{Nothing,_RealNumber}, relation.text)
    end
    all(row -> length(row) == length(names), rows) ||
        throw(DimensionMismatch("extension tuple arity must equal scope length"))
    widemul(length(rows), length(names)) <= limit || on_limit(:row_limit)
    rows_equal = map(rows) do row
        comparisons = [_RealCall(:eq, [name, value]) for (name, value) in zip(names, row) if !isnothing(value)]
        isempty(comparisons) && return _RealCall(:eq, [_RealNumber(0), _RealNumber(0)])
        return length(comparisons) == 1 ? only(comparisons) : _RealCall(:and, comparisons)
    end
    matches = if isempty(rows_equal)
        _RealCall(:eq, [_RealNumber(0), _RealNumber(1)])
    else
        length(rows_equal) == 1 ? only(rows_equal) : _RealCall(:or, rows_equal)
    end
    return relation.tag == "supports" ? matches : _RealCall(:not, [matches])
end

function _real_element_predicate(element, layouts, integer_domains, limit, on_limit)
    children = element.children
    tags = [child.tag for child in children]
    matrix = !isempty(tags) && first(tags) == "matrix"
    source_tag = matrix ? "matrix" : "list"
    member = tags == ["list", "value"]
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && all(child -> isempty(child.children), children) &&
        (member || tags in ([source_tag, "index", "value"], [source_tag, "index", "condition"])) ||
        throw(ArgumentError("XCSP3 real element requires a list or an indexed matrix"))
    if member
        source, target = children
        isempty(source.attributes) && isempty(target.attributes) ||
            throw(ArgumentError("unsupported XCSP3 real element membership attributes"))
        entries = _counting_tokens(source.text, layouts)
        length(entries) >= 2 || throw(ArgumentError("XCSP3 real element requires at least two entries"))
        length(entries) <= limit || on_limit(:row_limit)
        atom(token) = _is_scalar_reference(token) ? String(token) : _exact_real(token)
        value = atom(strip(target.text))
        return _RealCall(:or, [_RealCall(:eq, [atom(entry), value]) for entry in entries])
    end
    source, index_node, target_node = children
    attributes = matrix ? ("startRowIndex", "startColIndex") : ("startIndex",)
    all(in(attributes), keys(source.attributes)) && isempty(index_node.attributes) &&
        isempty(target_node.attributes) || throw(ArgumentError("unsupported XCSP3 real element attributes"))
    indices = _parsed_scalar_list(index_node.text, layouts)
    !isnothing(indices) && length(indices) == length(attributes) &&
        all(name -> haskey(integer_domains, name), indices) ||
        throw(ArgumentError("XCSP3 real element requires an integer variable for each index"))
    starts = map(name -> big(_parse_integer_literal(get(source.attributes, name, "0"))), attributes)
    condition = target_node.tag == "value" ?
        (; operator=:eq, target=_counting_atom(strip(target_node.text))) : _counting_condition(target_node.text)
    condition.operator in _RELATIONAL_OPERATORS ||
        throw(ArgumentError("XCSP3 real element requires a scalar comparison"))
    scalar(value::Integer) = _RealNumber(value)
    scalar(value::AbstractString) = String(value)
    value = scalar(condition.target)
    at_index(index, start, position) = _RealCall(:eq, [index, _RealNumber(start + position - 1)])
    selected(entry) = _RealCall(condition.operator, [scalar(entry), value])
    if matrix
        rows = _connection_matrix(source.text, layouts)
        length(rows) >= 2 && length(first(rows)) >= 2 &&
            all(row -> length(row) == length(first(rows)), rows) ||
            throw(DimensionMismatch("XCSP3 real element requires a rectangular matrix with at least two rows and columns"))
        widemul(length(rows), length(first(rows))) <= limit || on_limit(:row_limit)
        row_index, col_index = indices
        row_start, col_start = starts
        row_cases = map(enumerate(rows)) do (i, row)
            columns = [_RealCall(:and, [at_index(col_index, col_start, j), selected(entry)])
                for (j, entry) in enumerate(row)]
            _RealCall(:and, [at_index(row_index, row_start, i), _RealCall(:or, columns)])
        end
        return _RealCall(:or, row_cases)
    end
    entries = _counting_tokens(source.text, layouts)
    length(entries) >= 2 || throw(ArgumentError("XCSP3 real element requires at least two entries"))
    length(entries) <= limit || on_limit(:row_limit)
    cases = [_RealCall(:and, [at_index(only(indices), only(starts), i), selected(_counting_atom(entry))])
        for (i, entry) in enumerate(entries)]
    return _RealCall(:or, cases)
end

function _real_extremum_predicate(element, semantic, layouts)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] == ["list", "condition"] &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("XCSP3 real extremum requires a list and a condition"))
    operands = _parse_real_expression.(_sum_tokens(first(children).text, layouts))
    length(operands) >= 2 || throw(ArgumentError("XCSP3 real extremum requires at least two operands"))
    extremum = _RealCall(semantic === :minimum ? :min : :max, operands)
    operator, target = _real_condition_parts(last(children).text)
    if operator in _RELATIONAL_OPERATORS
        value = _is_scalar_reference(target) ? String(target) : _exact_real(target)
        return _RealCall(operator, [extremum, value])
    end
    bounds = _counting_interval(target)
    interval = if isnothing(bounds)
        intervals = _real_intervals(target)
        length(intervals) == 1 || throw(ArgumentError("XCSP3 real extremum requires one condition interval"))
        only(intervals)
    else
        _is_counting_interval(bounds) || throw(ArgumentError("inverted XCSP3 real extremum interval"))
        _RealInterval(_RealNumber(first(bounds)), _RealNumber(last(bounds)), false, false)
    end
    comparisons = _RealCall[]
    if !isnothing(interval.lower)
        push!(comparisons, _RealCall(interval.open_lower ? :gt : :ge, [extremum, interval.lower]))
    end
    if !isnothing(interval.upper)
        push!(comparisons, _RealCall(interval.open_upper ? :lt : :le, [extremum, interval.upper]))
    end
    inside = if isempty(comparisons)
        _RealCall(:eq, [extremum, extremum])
    else
        length(comparisons) == 1 ? only(comparisons) : _RealCall(:and, comparisons)
    end
    return operator === :in ? inside : _RealCall(:not, [inside])
end

function _real_extremum_index_predicate(element, semantic, layouts, integer_domains, limit, on_limit)
    children = element.children
    all(name -> name in ("id", "class", "rank"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] == ["list", "condition"] &&
        all(child -> isempty(child.children), children) ||
        throw(ArgumentError("XCSP3 real extremum index requires a list and a condition"))
    list, condition_node = children
    all(==("startIndex"), keys(list.attributes)) && isempty(condition_node.attributes) ||
        throw(ArgumentError("unsupported XCSP3 real extremum index attributes"))
    rank = Symbol(get(element.attributes, "rank", "any"))
    rank in (:first, :last, :any) || throw(ArgumentError("invalid XCSP3 real extremum rank"))
    start = big(_parse_integer_literal(get(list.attributes, "startIndex", "0")))
    operands = _parse_real_expression.(_sum_tokens(list.text, layouts))
    count = length(operands)
    count >= 2 || throw(ArgumentError("XCSP3 real extremum index requires at least two operands"))
    widemul(count, count) <= limit || on_limit(:row_limit)
    condition = _counting_condition(condition_node.text)
    condition.operator in _RELATIONAL_OPERATORS ||
        throw(ArgumentError("XCSP3 real extremum index requires a scalar comparison"))
    target = condition.target
    if target isa AbstractString
        haskey(integer_domains, target) ||
            throw(ArgumentError("XCSP3 real extremum index requires an integer target variable"))
        target = String(target)
    else
        target = _RealNumber(target)
    end
    weak, strict = semantic === :minimum_arg ? (:le, :lt) : (:ge, :gt)
    choices = map(eachindex(operands)) do index
        guards = map(filter(!=(index), eachindex(operands))) do other
            breaks_tie = (rank === :first && other < index) || (rank === :last && other > index)
            _RealCall(breaks_tie ? strict : weak, [operands[index], operands[other]])
        end
        push!(guards, _RealCall(condition.operator, [_RealNumber(start + index - 1), target]))
        _RealCall(:and, guards)
    end
    return _RealCall(:or, choices)
end

function _real_ordered_predicate(element, layouts)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && all(child -> isempty(child.children) && isempty(child.attributes), children) &&
        [child.tag for child in children] in (["list", "operator"], ["list", "lengths", "operator"]) ||
        throw(ArgumentError("XCSP3 real ordered requires a scalar list and an order operator"))
    names = _parsed_scalar_list(first(children).text, layouts)
    message = "XCSP3 real ordered requires at least two named operands"
    isnothing(names) && throw(ArgumentError(message))
    length(names) >= 2 || throw(ArgumentError(message))
    operator = Symbol(strip(last(children).text))
    operator in _ORDER_OPERATORS || throw(ArgumentError("unsupported XCSP3 real ordered operator"))
    lengths = if length(children) == 3
        values = _expanded_tokens(children[2].text, layouts; limit=length(names) - 1)
        length(values) == length(names) - 1 ||
            throw(DimensionMismatch("XCSP3 real ordered requires one length per adjacent pair"))
        [_is_scalar_reference(token) ? String(token) : _exact_real(token) for token in values]
    else
        nothing
    end
    comparisons = map(1:(length(names) - 1)) do index
        left = names[index]
        if !isnothing(lengths)
            left = _RealCall(:add, [left, lengths[index]])
        end
        _RealCall(operator, [left, names[index + 1]])
    end
    return length(comparisons) == 1 ? only(comparisons) : _RealCall(:and, comparisons)
end

function _real_all_distant_predicate(element, layouts, limit, on_limit)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] == ["list", "condition"] &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("XCSP3 real allDistant requires a scalar list and a condition"))
    names = _parsed_scalar_list(first(children).text, layouts)
    message = "XCSP3 real allDistant requires at least two named operands"
    isnothing(names) && throw(ArgumentError(message))
    length(names) >= 2 || throw(ArgumentError(message))
    condition = _counting_condition(last(children).text)
    condition.operator in _RELATIONAL_OPERATORS ||
        throw(ArgumentError("XCSP3 real allDistant requires a scalar comparison"))
    operand = condition.target
    target = if operand isa Integer
        _RealNumber(operand)
    elseif operand isa String
        operand
    else
        throw(ArgumentError("XCSP3 real allDistant requires a scalar comparison"))
    end
    count = length(names)
    widemul(count, count - 1) ÷ 2 <= limit || on_limit(:row_limit)
    comparisons = [_RealCall(condition.operator, [_RealCall(:dist, [names[i], names[j]]), target])
        for i in 1:(count - 1) for j in (i + 1):count]
    return length(comparisons) == 1 ? only(comparisons) : _RealCall(:and, comparisons)
end

function _real_incomparable_predicate(element, layouts, limit, on_limit)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && all(child -> child.tag == "list" &&
            isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("XCSP3 real allIncomparable requires scalar lists"))
    rows = map(children) do child
        row = _parsed_scalar_list(child.text, layouts)
        isnothing(row) && throw(ArgumentError("XCSP3 real allIncomparable requires named coordinates"))
        return row
    end
    width = _validate_comparison_rows(rows, _is_scalar_reference)
    count = length(rows)
    big(width) * count * (count - 1) <= limit || on_limit(:row_limit)
    function precedes_somewhere(left, right)
        return _RealCall(:or, [_RealCall(:lt, [a, b]) for (a, b) in zip(left, right)])
    end
    comparisons = [_RealCall(:and, [precedes_somewhere(rows[i], rows[j]),
            precedes_somewhere(rows[j], rows[i])])
        for i in eachindex(rows) for j in i+1:count]
    return length(comparisons) == 1 ? only(comparisons) : _RealCall(:and, comparisons)
end

function _real_lex_predicate(element, layouts, limit, on_limit)
    children = element.children
    matrix = [child.tag for child in children] == ["matrix", "operator"]
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && all(child -> isempty(child.children) && isempty(child.attributes), children) &&
        (matrix || (length(children) >= 3 && last(children).tag == "operator" &&
        all(child -> child.tag == "list", @view(children[1:end-1])))) ||
        throw(ArgumentError("XCSP3 real lex requires lists or a matrix and an order operator"))
    operator = Symbol(strip(last(children).text))
    operator in _ORDER_OPERATORS || throw(ArgumentError("unsupported XCSP3 real lex operator"))
    rows = matrix ? _connection_matrix(first(children).text, layouts) :
        [_counting_atom.(_counting_tokens(child.text, layouts)) for child in @view(children[1:end-1])]
    width = _validate_comparison_rows(rows, _is_counting_atom)
    height = length(rows)
    costs(length, pairs) = big(length) * (length + 1) ÷ 2 * pairs
    comparisons = costs(width, height - 1) + (matrix ? costs(height, width - 1) : 0)
    comparisons <= limit || on_limit(:row_limit)
    strict = operator in (:lt, :le) ? :lt : :gt
    scalar(value::Integer) = _RealNumber(value)
    scalar(value::AbstractString) = String(value)
    operands = [scalar.(row) for row in rows]
    function ordering(left, right)
        cases = map(eachindex(left)) do column
            comparison = _RealCall(column == length(left) ? operator : strict, [left[column], right[column]])
            column == 1 && return comparison
            prefix = [_RealCall(:eq, [left[i], right[i]]) for i in 1:(column - 1)]
            push!(prefix, comparison)
            return _RealCall(:and, prefix)
        end
        _RealCall(:or, cases)
    end
    adjacent(values) = [ordering(a, b) for (a, b) in zip(values, Iterators.drop(values, 1))]
    orderings = adjacent(operands)
    matrix && append!(orderings, adjacent(_comparison_columns(operands)))
    return length(orderings) == 1 ? only(orderings) : _RealCall(:and, orderings)
end

function _real_no_overlap_predicate(element, layouts, limit, on_limit)
    children = element.children
    all(name -> name in ("id", "class", "zeroIgnored"), keys(element.attributes)) &&
        isempty(element.text) && all(child -> isempty(child.children) && isempty(child.attributes), children) &&
        [child.tag for child in children] in (["origins", "lengths"], ["origins", "lengths", "zeroIgnored"]) ||
        throw(ArgumentError("XCSP3 real noOverlap requires origins and lengths"))
    legacy_zero = length(children) == 3
    legacy_zero && haskey(element.attributes, "zeroIgnored") &&
        throw(ArgumentError("XCSP3 real noOverlap specifies zeroIgnored twice"))
    ignore_zero = parse(Bool, lowercase(strip(get(element.attributes, "zeroIgnored",
        legacy_zero ? last(children).text : "true"))))
    origin_text = first(children).text
    origin_tokens = _no_overlap_rows(origin_text, layouts, String)
    compact_boxes = !occursin('(', origin_text) && any(value -> value isa Tuple, origin_tokens)
    max_lengths = compact_boxes ? sum(value -> value isa Tuple ? length(value) : 1, origin_tokens) :
        length(origin_tokens)
    width(token) = _is_scalar_reference(token) ? String(token) : _exact_real(token)
    length_tokens = _no_overlap_rows(children[2].text, layouts, width; limit=max_lengths)
    if compact_boxes && all(value -> !(value isa Tuple), length_tokens)
        origin_tokens = [name for row in origin_tokens for name in (row isa Tuple ? row : (row,))]
    end
    boxed = any(value -> value isa Tuple, origin_tokens)
    origin_rows = boxed ? origin_tokens : [(origin,) for origin in origin_tokens]
    length(origin_rows) >= 2 || throw(ArgumentError("XCSP3 real noOverlap requires at least two tasks"))
    rank = boxed && first(origin_rows) isa Tuple ? length(first(origin_rows)) : 1
    valid_row(row) = row isa Tuple && length(row) == rank
    (!boxed || rank >= 2) && all(valid_row, origin_rows) ||
        throw(DimensionMismatch("XCSP3 real noOverlap origins must have the same dimensions"))
    origins = [collect(String, row) for row in origin_rows]
    all(row -> all(_is_scalar_reference, row), origins) ||
        throw(ArgumentError("XCSP3 real noOverlap requires named coordinates"))
    count = length(origins)
    lengths = boxed ? length_tokens : [(width,) for width in length_tokens]
    length(lengths) == count && all(valid_row, lengths) ||
        throw(DimensionMismatch("XCSP3 real noOverlap requires one length per coordinate"))
    rank * (big(count) * (count - 1) ÷ 2 + count) <= limit || on_limit(:row_limit)
    ends = [[_RealCall(:add, [start, length]) for (start, length) in zip(origin, dimensions)]
        for (origin, dimensions) in zip(origins, lengths)]
    zero_length = zero(_RealNumber)
    checks = [_RealCall(:ge, [length, zero_length]) for dimensions in lengths for length in dimensions]
    for i in 1:(count - 1), j in (i + 1):count
        choices = _RealCall[]
        for axis in 1:rank
            push!(choices, _RealCall(:le, [ends[i][axis], origins[j][axis]]),
                _RealCall(:le, [ends[j][axis], origins[i][axis]]))
        end
        if ignore_zero
            append!(choices, (_RealCall(:eq, [length, zero_length]) for box in (i, j) for length in lengths[box]))
        end
        push!(checks, _RealCall(:or, choices))
    end
    return _RealCall(:and, checks)
end

function _real_intension_expression(element)
    children = element.children
    isempty(children) || (length(children) == 1 && only(children).tag == "function" && isempty(element.text)) ||
        throw(ArgumentError("invalid XCSP3 real intension"))
    return _parse_real_expression(isempty(children) ? element.text : only(children).text)
end

function _real_source_element(source, layouts, remaining, on_limit)
    if source isa CoreConstraint && source.semantic === :seqbin
        return _real_seqbin_element(source, remaining, on_limit)
    elseif source isa CoreConstraint && source.semantic === :slide && hasproperty(source.arguments, :template)
        element = _real_slide_element(source, remaining[], on_limit)
        remaining[] -= _slide_window_count(source.arguments)
        return element
    elseif source isa CoreConstraint && source.semantic === :slide &&
            get(source.attributes, "type", nothing) == "soft" && hasproperty(source.arguments, :element)
        return _real_soft_slide_element(source.arguments.element, layouts, remaining, on_limit)
    elseif source isa CoreConstraint && source.semantic in _LOGICAL_CONSTRAINTS && hasproperty(source.arguments, :children)
        children = [_real_source_element(child, layouts, remaining, on_limit) for child in source.arguments.children]
        return CoreElement(CORE_SEMANTIC_TO_TAG[source.semantic], copy(source.attributes), "", children)
    end
    remaining[] > 0 || on_limit(:row_limit)
    remaining[] -= 1
    if source isa Union{CoreConstraint,GenericConstraint} && source.semantic in _LOGICAL_CONSTRAINTS
        return source isa GenericConstraint ? source.element : _symbolic_constraint_element(source)
    end
    return _real_constraint_element(source)
end

function _real_seqbin_element(source, remaining, on_limit)
    all(name -> name in ("id", "class", _REIFICATION_ATTRIBUTES...), keys(source.attributes)) &&
        hasproperty(source.arguments, :hard) || throw(ArgumentError("unsupported XCSP3 real seqbin structure"))
    arguments = source.arguments
    windows = length(arguments.list) - 1
    2 * big(windows) <= remaining[] || on_limit(:row_limit)
    remaining[] -= 2 * windows
    hard, soft = arguments.hard.template, arguments.soft.template
    attributes = copy(soft.attributes)
    delete!(attributes, "violable")
    soft = CoreElement(soft.tag, attributes, soft.text, soft.children)
    mandatory, counted = CoreElement[], CoreElement[]
    _seqbin_windows(arguments) do names
        values = [names[parameter] for parameter in arguments.hard.parameters]
        push!(mandatory, _bind_real_window(hard, values))
        push!(counted, _bind_real_window(soft, values))
    end
    cost = CoreElement("cost", Dict{String,String}(), "(eq,$(arguments.number))", CoreElement[])
    count = CoreElement("realWindowCount", Dict("type"=>"soft"), "", [counted; cost])
    return CoreElement("and", copy(source.attributes), "", [mandatory; count])
end

function _real_soft_slide_element(element, layouts, remaining, on_limit)
    !isempty(element.children) && last(element.children).tag == "cost" ||
        throw(ArgumentError("XCSP3 real soft slide requires an explicit cost"))
    attributes = filter(pair -> first(pair) in ("id", "class", "circular"), element.attributes)
    bare = CoreElement("slide", attributes, element.text, element.children[1:end-1])
    root = EzXML.root(_parse_xml(_element_xml(bare)))
    source = _parse_core_constraint(root, layouts)
    hasproperty(source.arguments, :template) || throw(ArgumentError("unsupported XCSP3 real slide structure"))
    expanded = _real_slide_element(source, remaining[], on_limit)
    remaining[] -= _slide_window_count(source.arguments)
    attrs = copy(element.attributes)
    pop!(attrs, "circular", nothing)
    tag = haskey(attrs, "violationCost") ? "and" : "realWindowCount"
    return CoreElement(tag, attrs, "", [expanded.children; last(element.children)])
end

function _bind_real_window(element, values)
    substitute(text) = replace(text, r"%[0-9]+" => token -> values[parse(Int, token[2:end]) + 1])
    attributes = Dict(key => substitute(value) for (key, value) in element.attributes)
    children = CoreElement[_bind_real_window(child, values) for child in element.children]
    return CoreElement(element.tag, attributes, substitute(element.text), children)
end

function _real_slide_element(source, limit, on_limit)
    arguments = source.arguments
    _slide_window_count(arguments) <= limit || on_limit(:row_limit)
    windows = CoreElement[]
    _slide_windows(arguments) do names
        values = [names[parameter] for parameter in arguments.parameters]
        push!(windows, _bind_real_window(arguments.template, values))
    end
    # Keep the outer constraint attributes on the conjunction while allowing
    # a single window or the vacuous case using a neutral true predicate.
    neutral = CoreElement("intension", Dict{String,String}(), "eq(0,0)", CoreElement[])
    while length(windows) < 2
        push!(windows, neutral)
    end
    return CoreElement("and", copy(source.attributes), "", windows)
end


function _real_constant_cost_satisfies(condition, value)
    (; operator, target) = condition
    if operator in (:in, :notin)
        contains = if target isa Tuple
            _in_open_integer_interval(value, target)
        elseif target isa ExpressionCall && target.operator === :set
            # The weighted condition parser admits only literal integer sets.
            any(operand -> operand isa ExpressionLiteral && operand.value == value, target.operands)
        else
            throw(ArgumentError("XCSP3 real soft cost membership requires an integer interval or literal set"))
        end
        return operator === :in ? contains : !contains
    end
    target isa Integer || throw(ArgumentError("XCSP3 real soft cost comparison requires an integer operand"))
    return _compare_integer_condition(operator, value, target)
end

function _real_cost_test(condition, value)
    if condition.target isa AbstractString
        return "$(condition.operator)($value,$(condition.target))"
    end
    return _real_constant_cost_satisfies(condition, value) ? "eq(0,0)" : "eq(0,1)"
end

function _lower_real_fixed_cost(element, integer_domains)
    attrs = element.attributes
    semantic = get(CORE_TAG_TO_SEMANTIC, element.tag, nothing)
    all(name -> name in ("id", "class", "type", "violationCost", _REIFICATION_ATTRIBUTES...), keys(attrs)) &&
        haskey(attrs, "violationCost") && (semantic in (:intension, :sum) || semantic in _LOGICAL_CONSTRAINTS) &&
        !isempty(element.children) && last(element.children).tag == "cost" ||
        throw(ArgumentError("XCSP3 real soft constraints require a fixed penalty and an explicit cost"))
    penalty = _weighted_nonnegative(attrs["violationCost"])
    condition = _weighted_cost_condition(last(element.children), integer_domains)
    at_cost(value) = CoreElement("intension", Dict{String,String}(), _real_cost_test(condition, value), CoreElement[])
    body = CoreElement(element.tag, Dict{String,String}(), element.text, element.children[1:end-1])
    controls = filter(pair -> first(pair) in _REIFICATION_ATTRIBUTES, attrs)
    return CoreElement("ifThenElse", controls, "", [body, at_cost(0), at_cost(penalty)])
end

function _lower_real_reification(element, integer_domains)
    if get(element.attributes, "type", nothing) == "soft"
        if element.tag == "realWindowCount" || (element.tag == "and" && !haskey(element.attributes, "violationCost"))
            all(name -> name in ("id", "class", "type", _REIFICATION_ATTRIBUTES...), keys(element.attributes)) &&
                !isempty(element.children) && last(element.children).tag == "cost" ||
                throw(ArgumentError("XCSP3 real counted soft constraint requires an explicit cost"))
            cost = last(element.children)
            _weighted_cost_condition(cost, integer_domains)
            controls = filter(pair -> first(pair) in _REIFICATION_ATTRIBUTES, element.attributes)
            predicates = [_lower_real_reification(child, integer_domains) for child in element.children[1:end-1]]
            element = CoreElement("realWindowCount", controls, cost.text, predicates)
        else
            element = _lower_real_fixed_cost(element, integer_domains)
        end
    end
    reification = _reification(element.attributes)
    semantic = get(CORE_TAG_TO_SEMANTIC, element.tag, nothing)
    children = semantic in _LOGICAL_CONSTRAINTS ?
        [_lower_real_reification(child, integer_domains) for child in element.children] : element.children
    isnothing(reification) && return children === element.children ? element :
        CoreElement(element.tag, element.attributes, element.text, children)
    attribute, name = reification
    _require_binary_domain(integer_domains, name)
    attributes = copy(element.attributes)
    delete!(attributes, attribute)
    body = CoreElement(element.tag, attributes, element.text, children)
    flag = CoreElement("intension", Dict{String,String}(), "eq($name,1)", CoreElement[])
    tag = attribute == "reifiedBy" ? "iff" : "ifThen"
    operands = attribute == "hreifiedTo" ? [body, flag] : [flag, body]
    return CoreElement(tag, Dict{String,String}(), "", operands)
end

function _real_element_rows(element, layouts, slots, inverted, limit)
    element.tag == "realWindowCount" && return _real_counted_rows(element, layouts, slots, inverted, limit)
    children = element.children
    semantic = get(CORE_TAG_TO_SEMANTIC, element.tag, nothing)
    if semantic in _ARG_EXTREMA
        predicate = _real_extremum_index_predicate(element, semantic, layouts, slots.integer_domains, limit, _real_budget_limit)
        return _real_boolean(predicate, slots, inverted, limit)
    end
    if semantic === :no_overlap
        return _real_boolean(_real_no_overlap_predicate(element, layouts, limit, _real_budget_limit), slots, inverted, limit)
    end
    semantic === :sum_costs && throw(_NonAffineReal("XCSP3 real sumCosts requires polynomial lookups"))
    semantic === :bin_packing && throw(_NonAffineReal("XCSP3 real binPacking requires polynomial bin loads"))
    if semantic === :extension && get(element.attributes, "type", nothing) in _HYBRID_TYPES
        throw(_NonAffineReal("XCSP3 real hybrid extension requires polynomial table comparisons"))
    end
    semantic in (:regular, :mdd) &&
        throw(_NonAffineReal("XCSP3 real $(element.tag) requires polynomial transition comparisons"))
    semantic === :grammar && throw(_NonAffineReal("XCSP3 real grammar requires polynomial terminal comparisons"))
    all(name -> name in ("id", "class"), keys(element.attributes)) ||
        throw(ArgumentError("unsupported XCSP3 real constraint attributes"))
    if semantic in _LOGICAL_CONSTRAINTS
        return _real_logical_rows(element, semantic, layouts, slots, inverted, limit)
    end
    if semantic === :element
        predicate = _real_element_predicate(element, layouts, slots.integer_domains, limit, _real_budget_limit)
        return _real_boolean(predicate, slots, inverted, limit)
    end
    if semantic === :extension
        predicate = _real_extension_predicate(element, layouts, slots, limit, _real_budget_limit)
        return _real_boolean(predicate, slots, inverted, limit)
    end
    if semantic === :instantiation
        predicate = _real_instantiation_predicate(element, layouts, limit, _real_budget_limit)
        return _real_boolean(predicate, slots, inverted, limit)
    end
    if semantic in (:minimum, :maximum)
        return _real_boolean(_real_extremum_predicate(element, semantic, layouts), slots, inverted, limit)
    end
    if semantic === :ordered
        return _real_boolean(_real_ordered_predicate(element, layouts), slots, inverted, limit)
    end
    if semantic === :all_distant
        if length(children) >= 3 && all(child -> child.tag == "list", @view(children[1:end-1]))
            throw(_NonAffineReal("XCSP3 real allDistant lists require polynomial mismatch counts"))
        end
        predicate = _real_all_distant_predicate(element, layouts, limit, _real_budget_limit)
        return _real_boolean(predicate, slots, inverted, limit)
    end
    if semantic === :lex
        predicate = _real_lex_predicate(element, layouts, limit, _real_budget_limit)
        return _real_boolean(predicate, slots, inverted, limit)
    end
    if semantic === :all_incomparable
        predicate = _real_incomparable_predicate(element, layouts, limit, _real_budget_limit)
        return _real_boolean(predicate, slots, inverted, limit)
    end
    semantic === :cumulative && throw(_NonAffineReal("XCSP3 real cumulative requires a polynomial event profile"))
    semantic === :cardinality && throw(_NonAffineReal("XCSP3 real cardinality requires polynomial counts"))
    semantic === :precedence && throw(_NonAffineReal("XCSP3 real precedence requires polynomial occurrence comparisons"))
    semantic === :permutation && throw(_NonAffineReal("XCSP3 real permutation requires polynomial multiset comparisons"))
    semantic === :flow && throw(_NonAffineReal("XCSP3 real flow requires the polynomial profile"))
    semantic === :stretch && throw(_NonAffineReal("XCSP3 real stretch requires polynomial run comparisons"))
    semantic in _DISPERSION_CONSTRAINTS &&
        throw(_NonAffineReal("XCSP3 real $(element.tag) requires polynomial dispersion"))
    all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("unsupported XCSP3 real constraint structure"))
    if semantic === :intension
        return _real_boolean(_real_intension_expression(element), slots, inverted, limit)
    end
    semantic in (:count, :nvalues) && throw(_NonAffineReal("XCSP3 real $(element.tag) requires a polynomial count"))
    semantic === :knapsack && throw(_NonAffineReal("XCSP3 real knapsack requires polynomial weighted quantities"))
    semantic in (:all_equal, :all_different) &&
        throw(_NonAffineReal("XCSP3 real $(element.tag) requires polynomial comparisons"))
    semantic === :sum || throw(ArgumentError("unsupported XCSP3 real constraint $(element.tag)"))
    list, coefficients, operator, target = _real_sum_arguments(element)
    occursin('(', list) && throw(_NonAffineReal("XCSP3 real sum uses expression operands"))
    isnothing(_real_variable_weighted_terms(list, coefficients, layouts)) ||
        throw(_NonAffineReal("XCSP3 real sum uses variable coefficients"))
    affine = _real_affine_sum(list, coefficients, layouts, slots)
    if operator in (:in, :notin)
        intervals = _real_intervals(target)
        length(intervals) == 1 || throw(ArgumentError("a real sum condition needs one interval"))
        return _real_interval_rows(affine, only(intervals); complement = (operator === :notin) != inverted)
    end
    inverted && (operator = getproperty(_REAL_OPPOSITE, operator))
    return _real_comparison(operator, _real_sub(affine, _affine_real(_parse_real_expression(target), slots)))
end

_real_constant_row_holds(row) = row.strict ? row.upper > 0 : row.upper >= 0

function _real_remove_constant_rows(branches)
    result = Vector{_RealRow}[]
    for branch in branches
        any(row -> isempty(row.terms) && !_real_constant_row_holds(row), branch) && continue
        reduced = filter(row -> !isempty(row.terms), branch)
        isempty(reduced) && return [reduced]
        push!(result, reduced)
    end
    return result
end

function _real_counted_rows(element, layouts, slots, inverted, limit)
    cost = CoreElement("cost", Dict{String,String}(), element.text, CoreElement[])
    condition = _weighted_cost_condition(cost, slots)
    groups = [[_RealRow[]]]
    fixed_failures = 0
    for child in element.children
        yes = _real_remove_constant_rows(_real_element_rows(child, layouts, slots, false, limit))
        no = _real_remove_constant_rows(_real_element_rows(child, layouts, slots, true, limit))
        if length(yes) == 1 && isempty(only(yes)) && isempty(no)
            continue
        elseif length(no) == 1 && isempty(only(no)) && isempty(yes)
            fixed_failures += 1
            continue
        end
        sum(length, groups; init=big(0)) * (length(yes) + big(length(no))) <= limit ||
            throw(_NonAffineReal("XCSP3 real violation count exceeds the affine branch budget"))
        next = [Vector{_RealRow}[] for _ in 1:(length(groups) + 1)]
        for (index, group) in enumerate(groups)
            append!(next[index], _real_combine_branches((group, yes), true, limit))
            append!(next[index+1], _real_combine_branches((group, no), true, limit))
        end
        groups = next
    end
    result = Vector{_RealRow}[]
    for (index, group) in enumerate(groups)
        count = fixed_failures + index - 1
        if condition.target isa AbstractString
            predicate = _parse_real_expression(_real_cost_test(condition, count))
            required = _real_boolean(predicate, slots, inverted, limit)
            length(result) + big(length(group)) * length(required) <= limit ||
                throw(_NonAffineReal("XCSP3 real violation count exceeds the affine branch budget"))
            append!(result, _real_combine_branches((group, required), true, limit))
        elseif _real_constant_cost_satisfies(condition, count) != inverted
            append!(result, group)
        end
    end
    return result
end

function _real_logical_rows(element, semantic, layouts, slots, inverted, limit)
    children = element.children
    _logical_arity(semantic, length(children)) && isempty(element.text) ||
        throw(ArgumentError("invalid XCSP3 real meta-constraint $(element.tag)"))
    compile(child, negate) = _real_element_rows(child, layouts, slots, negate, limit)
    if semantic === :not
        return compile(only(children), !inverted)
    elseif semantic in (:xor, :iff)
        return _real_parity_branches(compile, semantic, children, inverted, limit)
    elseif semantic === :if_then
        a, b = children
        return _real_combine_branches((compile(a, !inverted), compile(b, inverted)), inverted, limit)
    elseif semantic === :if_then_else
        a, b, c = children
        yes = _real_combine_branches((compile(a, false), compile(b, inverted)), true, limit)
        no = _real_combine_branches((compile(a, true), compile(c, inverted)), true, limit)
        return _real_combine_branches((yes, no), false, limit)
    end
    return _real_combine_branches([compile(child, inverted) for child in children],
        (semantic === :and) != inverted, limit)
end

function _real_objective(source::Union{MinimizeObjective,MaximizeObjective}, layouts, slots)
    source.type === Expression && return _affine_real(_parse_real_expression(source.expression), slots)
    _real_nonlinear_objective_type(source) === nothing || throw(_NonAffineReal("non-affine XCSP3 real specialized objective"))
    source.type === Sum || throw(ArgumentError("the XCSP3 affine real profile requires an affine objective"))
    list = join(_instance_reference.(source.variables), ' ')::AbstractString
    coefficients = isempty(source.coefficients) ? nothing : join(source.coefficients, ' ')
    return _real_affine_sum(list, coefficients, layouts, slots)
end

function _real_objective(source::GenericObjective, layouts, slots)
    _real_nonlinear_objective_type(source) === nothing || throw(_NonAffineReal("non-affine XCSP3 real specialized objective"))
    element = source.element
    get(element.attributes, "type", nothing) == "sum" ||
        throw(ArgumentError("unsupported XCSP3 affine real objective structure"))
    list, coefficients = _real_objective_lists(element)
    isnothing(_real_variable_weighted_terms(list, coefficients, layouts)) ||
        throw(_NonAffineReal("XCSP3 real objective uses variable coefficients"))
    return _real_affine_sum(list, coefficients, layouts, slots)
end

struct _RealPiecewiseObjective
    pieces::Vector{Tuple{Vector{_RealRow},_RealAffine}}
end

function _real_list_extremum(source, operator, layouts, slots, remaining, check_time)
    list, coefficients = _real_objective_terms(source)
    list isa AbstractString || throw(ArgumentError("real weighted terms require operands"))
    isnothing(_real_variable_weighted_terms(list, coefficients, layouts)) ||
        throw(_NonAffineReal("XCSP3 real objective uses variable coefficients"))
    operands = _real_weighted_terms(list, coefficients, layouts, slots)
    length(operands) == 1 && return only(operands)
    count = length(operands)
    count <= div(remaining, count + 1) || throw(_RealSearchLimit(:row_limit))
    comparison = operator === :min ? :le : :ge
    pieces = map(eachindex(operands)) do i
        value = operands[i]
        guards = _RealRow[]
        for j in eachindex(operands)
            i == j && continue
            check_time()
            append!(guards, only(_real_comparison(comparison, _real_sub(value, operands[j]))))
        end
        return guards, value
    end
    return _RealPiecewiseObjective(pieces)
end

function _real_piecewise_objective(expression, slots, max_rows, check_time)
    pieces = Tuple{Vector{_RealRow},_RealAffine}[]
    remaining = max_rows
    function collect_pieces(value, guards)
        check_time()
        isempty(guards) && return
        split = _real_split_piecewise(value, remaining)
        if split === nothing
            affine = _affine_real(value, slots)
            for guard in guards
                remaining -= length(guard) + 2
                remaining >= 0 || throw(_RealSearchLimit(:row_limit))
                push!(pieces, (guard, affine))
            end
            return
        end
        for (condition, branch) in split
            check_time()
            test = _real_boolean(condition, slots, false, remaining)
            collect_pieces(branch, _real_combine_branches((guards, test), true, remaining))
        end
    end
    collect_pieces(expression, [_RealRow[]])
    return _RealPiecewiseObjective(pieces)
end

function _unconditional_real_unary_rows(groups, count)
    unary = [_RealRow[] for _ in 1:count]
    for group in groups
        length(group) == 1 || continue
        for row in only(group)
            length(row.terms) == 1 || continue
            push!(unary[only(keys(row.terms))], row)
        end
    end
    return unary
end

function _narrow_real_components(domain, rows, index)
    isempty(rows) && return domain
    narrowed = _RealInterval[]
    variable = _real_variable(index)
    for component in domain
        bounds = only(_real_interval_rows(variable, component))
        range = _real_coordinate_bounds(Iterators.flatten((bounds, rows)), index, ())
        valid = isnothing(range.lower) || isnothing(range.upper) || range.lower < range.upper ||
            (range.lower == range.upper && !range.open_lower && !range.open_upper)
        valid && push!(narrowed, range)
    end
    return narrowed
end

function _prepare_real(instance; max_variables, max_rows, max_branches,
    check_time=Returns(nothing), allow_piecewise_objective=true)
    instance.type in ("NCSP", "NCOP", "CSP", "COP") && _has_real_variables(instance) ||
        throw(ArgumentError("expected an XCSP3 model with real variables"))
    for budget in (max_variables, max_rows, max_branches)
        _is_xcsp_integer(budget) && 0 <= budget <= typemax(Int) || throw(ArgumentError("invalid XCSP3 affine budget"))
    end
    check_time()
    layouts = _solution_array_layouts(instance)
    names, domains, integer_domains = _real_domains(instance, layouts, max_variables, max_rows;
        check_time, on_limit=_real_budget_limit)
    slots = _RealSlots(Dict(name => i for (i, name) in enumerate(names)), integer_domains)
    groups = Vector{Vector{_RealRow}}[]
    row_count = 0
    remaining_elements = Ref(max_rows)
    function add(group)
        remaining = max_rows - row_count
        count = sum(length, group; init = big(0))
        count <= remaining || throw(_RealSearchLimit(:row_limit))
        row_count += Int(count)
        length(group) == 1 && isempty(only(group)) && return
        push!(groups, group)
    end
    for constraint in instance.constraints
        check_time()
        source = _real_source_element(constraint, layouts, remaining_elements,
            _real_budget_limit)
        element = _lower_real_reification(source, integer_domains)
        add(_real_element_rows(element, layouts, slots, false, max(1, max_rows)))
    end
    source_groups = copy(groups)
    empty!(groups)
    unary = _unconditional_real_unary_rows(source_groups, length(names))
    declared_domains = copy(domains)
    for (index, domain) in enumerate(domains)
        check_time()
        if haskey(integer_domains, names[index])
            narrowed = _narrow_real_components(domain, unary[index], index)
            domains[index] = domain = _real_integer_points(narrowed, (max_rows - row_count) ÷ 2;
                check_time, on_limit=status -> throw(_RealSearchLimit(status, :integer_domain)))
        end
        variable = _real_variable(index)
        add([only(_real_interval_rows(variable, bounds)) for bounds in domain])
    end
    source_group_start = length(groups) + 1
    append!(groups, source_groups)
    objectives = instance.objectives
    optimize = instance.type in ("NCOP", "COP")
    (optimize ? !isnothing(objectives) && length(objectives) == 1 : isnothing(objectives) || isempty(objectives)) ||
        throw(ArgumentError("a real satisfaction problem has no objectives and optimization needs one"))
    original = optimize ? only(objectives::Vector{AbstractObjective}) : nothing
    objective = if isnothing(original)
        nothing
    elseif allow_piecewise_objective && _real_nonlinear_objective_type(original) in (:min, :max)
        _real_list_extremum(original, _real_nonlinear_objective_type(original),
            layouts, slots, max_rows - row_count, check_time)
    else
        try
            _real_objective(original, layouts, slots)
        catch failure
            failure isa _NonAffineReal && allow_piecewise_objective &&
                original isa Union{MinimizeObjective,MaximizeObjective} && original.type === Expression || rethrow()
            expression = _parse_real_expression(original.expression)
            _real_split_piecewise(expression, max_rows) === nothing && rethrow()
            _real_piecewise_objective(expression, slots, max_rows - row_count, check_time)
        end
    end
    minimize = original isa MinimizeObjective || (original isa GenericObjective && original.sense === :minimize)
    return (; names, domains, declared_domains, integer_domains, groups, source_group_start, objective, minimize)
end

struct _RealSearchLimit <: Exception
    status::Symbol
    phase::Symbol
end
_RealSearchLimit(status::Symbol) = _RealSearchLimit(status, :search)

_real_integer_domain_limit(error) = error isa _RealSearchLimit && error.phase === :integer_domain

_check_real_deadline(started, seconds) =
    (time_ns() - started) / 1e9 < seconds || throw(_RealSearchLimit(:time_limit))

function _unique_real_rows(rows, limit, check_time!)
    strongest = Dict{Tuple,_RealRow}()
    for row in rows
        check_time!()
        if isempty(row.terms)
            _real_constant_row_holds(row) || return nothing
            continue
        end
        ordered = length(row.terms) == 1 ? (only(row.terms),) :
            sort!(collect(row.terms); by = first)
        leading = last(first(ordered))
        unit = leading == 1 || leading == -1
        if unit
            key, upper = Tuple(ordered), row.upper
        else
            factor = abs(leading)
            key = Tuple(index => coefficient / factor for (index, coefficient) in ordered)
            upper = row.upper / factor
        end
        previous = get(strongest, key, nothing)
        if isnothing(previous) || upper < previous.upper || (upper == previous.upper && row.strict && !previous.strict)
            # Projection treats stored row coefficients as read-only.
            strongest[key] = unit ? row : _RealRow(Dict{Int,_RealNumber}(key), upper, row.strict)
            length(strongest) <= limit || throw(_RealSearchLimit(:row_limit))
        end
    end
    return collect(values(strongest))
end

function _real_next_column(rows, variables, preserve)
    counts = Dict{Int,Tuple{Int,Int}}()
    for row in rows, (index, coefficient) in row.terms
        index <= variables && index != preserve || continue
        above, below = get(counts, index, (0, 0))
        counts[index] = coefficient > 0 ? (above + 1, below) : (above, below + 1)
    end
    isempty(counts) && return nothing
    score(index) = (prod(big, counts[index]), sum(counts[index]), index)
    return argmin(score, keys(counts))
end

function _combine_real_rows(positive, negative, index)
    a, b = -negative.terms[index], positive.terms[index]
    coefficients = Dict(column => a * value for (column, value) in positive.terms if column != index)
    for (column, value) in negative.terms
        column == index && continue
        coefficients[column] = get(coefficients, column, zero(_RealNumber)) + b * value
    end
    filter!(entry -> !iszero(last(entry)), coefficients)
    return _RealRow(coefficients, a * positive.upper + b * negative.upper, positive.strict || negative.strict)
end

function _project_real_rows(rows, variables, check_time!, check_pair!, max_rows; preserve = nothing)
    rows = _unique_real_rows(rows, max_rows, check_time!)
    isnothing(rows) && return nothing
    layers = Tuple{Int,Vector{_RealRow}}[]
    while true
        check_time!()
        index = _real_next_column(rows, variables, preserve)
        isnothing(index) && break
        positive, negative, independent = _RealRow[], _RealRow[], _RealRow[]
        for row in rows
            check_time!()
            coefficient = get(row.terms, index, zero(_RealNumber))
            push!(coefficient > 0 ? positive : coefficient < 0 ? negative : independent, row)
        end
        isnothing(preserve) && push!(layers, (index, [positive; negative]))
        pairs = (_combine_real_rows(a, b, index) for a in positive for b in negative if check_pair!())
        rows = _unique_real_rows(Iterators.flatten((independent, pairs)), max_rows, check_time!)
        isnothing(rows) && return nothing
    end
    return (; rows, layers)
end

function _real_coordinate_bounds(rows, index, point)
    lower = upper = nothing
    open_lower = open_upper = false
    for row in rows
        coefficient = row.terms[index]
        rest = sum((weight * point[column] for (column, weight) in row.terms if column != index);
            init = zero(_RealNumber))
        bound = (row.upper - rest) / coefficient
        if coefficient > 0 && (isnothing(upper) || bound < upper || (bound == upper && row.strict))
            upper, open_upper = bound, row.strict
        elseif coefficient < 0 && (isnothing(lower) || bound > lower || (bound == lower && row.strict))
            lower, open_lower = bound, row.strict
        end
    end
    return _RealInterval(lower, upper, open_lower, open_upper)
end

function _real_interior(bounds)
    (; lower, upper) = bounds
    if isnothing(lower)
        return isnothing(upper) ? zero(_RealNumber) : upper - 1
    elseif isnothing(upper)
        return lower + 1
    end
    return (lower + upper) / 2
end

function _solve_real_branch(model, rows, objective, check_time!, check_pair!, max_rows)
    optimize = !isnothing(objective)
    n = length(model.names)
    objective_index = n + 1
    if optimize
        link = _real_sub(_real_variable(objective_index), objective)
        append!(rows, only(_real_comparison(:eq, link)))
    end
    projected = _project_real_rows(rows, n, check_time!, check_pair!, max_rows)
    isnothing(projected) && return nothing
    point = fill(zero(_RealNumber), n + Int(optimize))
    bound = nothing
    attained = false
    if optimize
        range = _real_coordinate_bounds(projected.rows, objective_index, point)
        if !isnothing(range.lower) && !isnothing(range.upper) &&
                (range.lower > range.upper || (range.lower == range.upper && (range.open_lower || range.open_upper)))
            return nothing
        end
        bound = model.minimize ? range.lower : range.upper
        attained = !isnothing(bound) && !(model.minimize ? range.open_lower : range.open_upper)
        point[objective_index] = attained ? bound : _real_interior(range)
    end
    for (index, local_rows) in Iterators.reverse(projected.layers)
        check_time!()
        point[index] = _real_interior(_real_coordinate_bounds(local_rows, index, point))
    end
    resize!(point, n)
    _real_feasible(model, point) || error("the projected point does not satisfy the XCSP3 affine source")
    assignment = Dict(name => point[index] for (index, name) in enumerate(model.names))
    objective_value = optimize ? _real_evaluate(objective, point) : nothing
    return (; assignment, objective_value, bound, attained)
end

"""
    solve_real(instance; max_variables=1000, max_rows=100000, max_pairs=100000,
        max_branches=10000, time_limit_sec=1.0)

Project rational affine XCSP3 constraints by exact variable elimination. A
strict inequality retains its open endpoint throughout elimination. A finite
unattained objective bound reports `:infimum` or `:supremum`. `:unbounded`
reports a feasible point and no finite bound. Budget limits preserve any
completed incumbent and make no claim about optimality or infeasibility.
Set `polynomial_fallback=true` to route supported non-affine models
to `solve_polynomial_real` when the Z3 extension is loaded, or to obtain
an existence or infeasibility certificate for a unary exponential comparison.
An existence certificate returns `:enclosure_proven` with no point assignment.
Supported affine logarithmic objective bounds return an exact expression and
a rational enclosure, without assigning a rational point to a transcendental optimum.
"""
function solve_real(instance::Instance; max_variables::Integer = 1000, max_rows::Integer = 100000,
    max_pairs::Integer = 100000, max_branches::Integer = 10000, time_limit_sec::Real = 1.0,
    polynomial_fallback::Bool = false)
    started = time_ns()
    _validate_real_search_limits(max_pairs, time_limit_sec)
    combination = _real_objective_combination(instance)
    if combination !== :scalar
        polynomial_fallback || throw(ArgumentError("enable the polynomial profile for XCSP3 real objective combinations"))
        return _solve_real_polynomial(instance, started, time_limit_sec, max_variables,
            max_rows, max_pairs, max_branches)
    end
    model = try
        _prepare_real(instance; max_variables, max_rows, max_branches,
            check_time=() -> _check_real_deadline(started, time_limit_sec))
    catch failure
        if polynomial_fallback && _real_integer_domain_limit(failure)
            return _solve_real_polynomial(instance, started, time_limit_sec, max_variables,
                max_rows, max_pairs, max_branches)
        end
        failure isa _RealSearchLimit && return _affine_real_result(failure.status)
        failure isa _NonAffineReal || rethrow()
        polynomial_fallback || throw(ArgumentError(failure.message))
        exponential = _real_exponential_source(instance)
        if !isnothing(exponential)
            return _solve_real_exponential(instance, exponential, started, time_limit_sec;
                max_variables, max_rows, max_pairs, max_branches)
        end
        logarithmic = _solve_real_log_objective(instance, started, time_limit_sec;
            max_variables, max_rows, max_pairs, max_branches)
        isnothing(logarithmic) || return logarithmic
        return _solve_real_polynomial(instance, started, time_limit_sec, max_variables,
            max_rows, max_pairs, max_branches)
    end
    return _solve_prepared_real(model, started, max_rows, max_pairs, max_branches, time_limit_sec)
end

function _validate_real_search_limits(max_pairs, time_limit_sec)
    _is_xcsp_integer(max_pairs) && 0 <= max_pairs <= typemax(Int) || throw(ArgumentError("invalid real pair budget"))
    !(time_limit_sec isa Bool) && isfinite(time_limit_sec) && time_limit_sec >= 0 ||
        throw(ArgumentError("invalid time budget"))
    return nothing
end

function _solve_prepared_real(model, started, max_rows, max_pairs, max_branches, time_limit_sec)
    widths = length.(model.groups)
    objective = model.objective
    objective isa _RealPiecewiseObjective && push!(widths, length(objective.pieces))
    search_space = prod(big, widths; init = big(1))
    positions = ones(Int, length(widths))
    visited = 0
    pairs = 0
    incumbent = best_bound = nothing
    attained = false
    status = :infeasible
    check_time() = _check_real_deadline(started, time_limit_sec)
    function check_pair!()
        pairs < max_pairs || throw(_RealSearchLimit(:pair_limit))
        check_time()
        pairs += 1
        return true
    end
    better(left, right) = model.minimize ? left < right : left > right
    if !iszero(search_space)
        try
            while true
                visited < max_branches || throw(_RealSearchLimit(:branch_limit))
                check_time()
                rows = _RealRow[]
                for (group, index) in zip(model.groups, positions)
                    append!(rows, group[index])
                end
                branch_objective = objective
                if objective isa _RealPiecewiseObjective
                    guards, branch_objective = objective.pieces[last(positions)]
                    append!(rows, guards)
                end
                result = _solve_real_branch(model, rows, branch_objective, check_time, check_pair!, max_rows)
                visited += 1
                if !isnothing(result)
                    if isnothing(model.objective)
                        incumbent = result
                        status = :feasible
                        break
                    end
                    if isnothing(incumbent) || better(result.objective_value, incumbent.objective_value)
                        incumbent = result
                    end
                    if isnothing(result.bound)
                        status = :unbounded
                        best_bound = nothing
                        break
                    end
                    if isnothing(best_bound) || better(result.bound, best_bound)
                        best_bound, attained = result.bound, result.attained
                    elseif result.bound == best_bound
                        attained |= result.attained
                    end
                end
                if !_advance_domain_indices!(positions, widths)
                    status = isnothing(incumbent) ? :infeasible : attained ? :optimal :
                        model.minimize ? :infimum : :supremum
                    break
                end
            end
        catch error
            error isa _RealSearchLimit || rethrow()
            status = error.status
        end
    end
    return _affine_real_result(status, incumbent, best_bound; visited, search_space, pairs)
end

function _affine_real_result(status, incumbent=nothing, best_bound=nothing; visited=0, search_space=nothing, pairs=0)
    bound_proven = status in (:optimal, :infimum, :supremum)
    return (; status, assignment = isnothing(incumbent) ? nothing : incumbent.assignment,
        objective_value = isnothing(incumbent) ? nothing : incumbent.objective_value,
        objective_bound = bound_proven ? best_bound : nothing, bound_proven,
        optimality_proven = status === :optimal, infeasibility_proven = status === :infeasible,
        unbounded_proven = status === :unbounded, visited, search_space, elimination_pairs = pairs)
end

_real_evaluate(a::_RealAffine, point) = a.constant + sum((coefficient * point[index]
    for (index, coefficient) in a.terms); init = zero(_RealNumber))

function _real_evaluate(objective::_RealPiecewiseObjective, point)
    for (guards, affine) in objective.pieces
        all(row -> _real_satisfies(row, point), guards) && return _real_evaluate(affine, point)
    end
    error("no XCSP3 objective branch applies to the feasible point")
end

function _solve_real_polynomial(instance, started, seconds, max_variables, max_rows, max_pairs, max_branches)
    _is_xcsp_integer(max_branches) && 0 <= max_branches <= typemax(Int) ||
        throw(ArgumentError("invalid XCSP3 real branch budget"))
    remaining = max(0.0, seconds - (time_ns() - started) / 1e9)
    if iszero(max_branches) && _real_objective_combination(instance) === :scalar
        return _polynomial_result(:branch_limit)
    end
    return solve_polynomial_real(instance; max_variables, max_rows, max_steps=max_pairs,
        max_rounds=max_branches, time_limit_sec=remaining)
end

function _real_satisfies(row, point)
    left = sum((coefficient * point[index] for (index, coefficient) in row.terms); init = zero(_RealNumber))
    return row.strict ? left < row.upper : left <= row.upper
end

_real_feasible(model, point) = all(group -> any(branch -> all(row -> _real_satisfies(row, point), branch), group), model.groups)

"""Verify feasibility and recompute the objective of an affine real XCSP3 assignment exactly."""
function verify_real_solution(instance::Instance, assignment::AbstractDict;
    max_variables::Integer = 1000, max_rows::Integer = 100000, max_branches::Integer = 10000)
    model = try
        _prepare_real(instance; max_variables, max_rows, max_branches)
    catch failure
        failure isa _RealSearchLimit && _real_budget_error(failure.status)
        failure isa _NonAffineReal || rethrow()
        throw(ArgumentError(failure.message))
    end
    return _verify_real_point(model, assignment)
end

function _verify_real_point(model, assignment)
    invalid = (; feasible = false, objective_value = nothing)
    length(assignment) == length(model.names) || return invalid
    point = _RealNumber[]
    for name in model.names
        value = get(assignment, name, nothing)
        value isa Union{Integer,Rational,AbstractFloat} && !(value isa Bool) && isfinite(value) || return invalid
        push!(point, _RealNumber(value))
    end
    _real_feasible(model, point) || return invalid
    return (; feasible = true, objective_value = isnothing(model.objective) ? nothing : _real_evaluate(model.objective, point))
end

@testitem "XCSP3 affine projection checks time during row normalization" tags=[:real_affine, :solver] begin
    variable = XCSP3._real_variable(1)
    rows = only(XCSP3._real_comparison(:eq, variable))
    visits = Ref(0)
    function check_time()
        visits[] += 1
        visits[] < 2 || throw(XCSP3._RealSearchLimit(:time_limit))
    end
    check_pair() = error("No elimination pair should be generated")
    @test_throws XCSP3._RealSearchLimit XCSP3._project_real_rows(rows, 1, check_time, check_pair, 2; preserve=1)
    @test visits[] == 2
end

@testitem "XCSP3 normalized affine rows preserve strict bounds and orientation" tags=[:real_affine, :solver] begin
    row(terms, upper, strict=false) =
        XCSP3._RealRow(Dict{Int,XCSP3._RealNumber}(terms), upper, strict)
    closed = row([1 => 1], 1//2)
    strict = row([1 => 2], 1, true)
    reverse = row([1 => -1], -1//2)
    for equivalent in ([closed, strict], [strict, closed])
        strongest = only(XCSP3._unique_real_rows(equivalent, 1, Returns(nothing)))
        @test strongest.terms == closed.terms
        @test strongest.upper == 1//2 && strongest.strict
    end
    @test length(XCSP3._unique_real_rows([strict, reverse], 2, Returns(nothing))) == 2
    @test_throws XCSP3._RealSearchLimit XCSP3._unique_real_rows([strict, reverse], 1, Returns(nothing))
    multivariate = row([3 => 2//3, 1 => -1], 7//9)
    @test only(XCSP3._unique_real_rows([multivariate], 1, Returns(nothing))) === multivariate
end

@testitem "XCSP3 affine real domains, projections and exact objective bounds" tags=[:real_affine, :solver] begin
    using XCSP3

    function fixture(variables, constraints = "", objective = "")
        kind = isempty(objective) ? "NCSP" : "NCOP"
        parse_instance("""
            <instance format="XCSP3" type="$kind"><variables>$variables</variables>
              <constraints>$constraints</constraints>$objective</instance>
            """)
    end
    bits = join(("<var id=\"$name\" type=\"real\">[0,1]</var>" for name in ("x", "y", "z")))
    a = "<intension>gt(x,0)</intension>"
    b = "<sum><list>y</list><condition>(in,]0,1])</condition></sum>"
    c = "<intension>gt(z,0)</intension>"
    for (family, xml, expected) in ((:and, "<and>$a$b</and>", (x,y,z) -> x & y),
        (:or, "<or>$a$b</or>", (x,y,z) -> x | y), (:not, "<not>$b</not>", (x,y,z) -> !y),
        (:xor, "<xor>$a$b$c</xor>", (x,y,z) -> xor(xor(x,y),z)),
        (:iff, "<iff>$a$b$c</iff>", (x,y,z) -> x == y == z),
        (:if_then, "<ifThen>$a$b</ifThen>", (x,y,z) -> !x || y),
        (:if_then_else, "<ifThenElse>$a$b$c</ifThenElse>", (x,y,z) -> x ? y : z)), inverted in (false, true)
        entry = coverage_entry(family, :real_affine_children)
        @test entry.verify_assignment && :exact_rational_affine in entry.execution_profiles
        model = fixture(bits, inverted ? "<not>$xml</not>" : xml)
        roundtrip = parse_instance(write_instance(model; preserve_structure = false))
        for values in Iterators.product((false,true), (false,true), (false,true))
            @test verify_real_solution(roundtrip, Dict(zip(("x", "y", "z"), Int.(values)))).feasible ==
                (expected(values...) != inverted)
        end
    end
    impossible = fixture(bits, "<and>$a<not>$a</not></and>")
    @test solve_real(impossible; time_limit_sec = 60).infeasibility_proven
    mixed = fixture("""
        <var id="x" type="real">[1/3,2]</var>
        <var id="i">0..2</var><array id="b" size="[2]">0..1</array>
        <array id="c" size="[2]" as="b"/>
        """, """
        <intension>eq(x,i)</intension><intension>eq(b[0],0)</intension>
        <intension>eq(b[1],1)</intension><intension>eq(c[0],1)</intension>
        <intension>eq(c[1],0)</intension>
        """, "<objectives><minimize>x</minimize></objectives>")
    result_mixed = solve_real(mixed; time_limit_sec = 60)
    @test result_mixed.optimality_proven && result_mixed.objective_value == 1
    @test verify_real_solution(mixed, result_mixed.assignment).feasible
    @test !verify_real_solution(mixed, merge(result_mixed.assignment, Dict("x" => 1//2, "i" => 1//2))).feasible
    limited = solve_real(mixed; max_rows = 5, time_limit_sec = 60)
    @test limited.status === :row_limit
    @test limited.assignment === nothing && !limited.infeasibility_proven
    wide = "<var id=\"x\" type=\"real\">[0,2]</var><var id=\"i\">0..1000000000000</var>"
    bounded = fixture(wide, "<intension>and(gt(i,1/3),lt(i,4/3),eq(x,i))</intension>")
    reduced = solve_real(bounded; max_rows=16, max_branches=1, time_limit_sec=60)
    @test reduced.assignment == Dict("x" => 1, "i" => 1)
    @test verify_real_solution(bounded, reduced.assignment; max_rows=16).feasible
    result_xml = RealSolution(:solution, ["x", "i"], [1, 1])
    @test validate_solution(result_xml; instance=bounded)
    @test verify_solution(bounded, result_xml; max_rows=16, time_limit_sec=60).feasible
    wrong = RealSolution(:solution, ["x", "i"], [2, 2])
    @test validate_solution(wrong; instance=bounded)
    @test !verify_solution(bounded, wrong; max_rows=16, time_limit_sec=60).feasible
    fractional = RealSolution(:solution, ["i"], [1//2])
    @test_throws ArgumentError validate_solution(fractional; instance=bounded)
    absent = fixture(wide, "<intension>and(gt(i,1/3),lt(i,2/3))</intension>")
    @test solve_real(absent; max_rows=16, time_limit_sec=60).infeasibility_proven
    slide = fixture("<array id=\"x\" type=\"real\" size=\"[3]\" startIndex=\"1\">[0,2]</array>",
        "<slide><list>x[]</list><intension>eq(sub(%1,%0),1/2)</intension></slide>",
        "<objectives><minimize>x[3]</minimize></objectives>")
    slide_result = solve_real(slide; time_limit_sec=60)
    @test slide_result.optimality_proven && slide_result.objective_bound == 1
    @test :exact_rational_affine in coverage_entry(:slide, :real_intensional_windows).execution_profiles
    @test verify_real_solution(slide, slide_result.assignment).feasible
    @test !verify_real_solution(slide, Dict("x[1]"=>0, "x[2]"=>1, "x[3]"=>1)).feasible
    not_slide = fixture("<array id=\"x\" type=\"real\" size=\"[3]\">[0,1]</array>",
        "<not><slide><list>x[]</list><intension>eq(%0,%1)</intension></slide></not>")
    @test verify_real_solution(not_slide, Dict("x[0]"=>0, "x[1]"=>0, "x[2]"=>1)).feasible
    @test !verify_real_solution(not_slide, Dict("x[0]"=>0, "x[1]"=>0, "x[2]"=>0)).feasible
    soft = fixture("<var id=\"x\" type=\"real\">[0,0]</var><var id=\"c\">0 7</var>",
        "<intension type=\"soft\" violationCost=\"7\"><function>gt(x,0)</function><cost>c</cost></intension>",
        "<objectives><minimize>c</minimize></objectives>")
    soft = parse_instance(write_instance(soft; preserve_structure=false))
    soft_result = solve_real(soft; time_limit_sec=60)
    @test soft_result.optimality_proven && soft_result.objective_bound == 7
    @test :exact_rational_affine in coverage_entry(:soft_constraints, :real_fixed_penalty_explicit_cost).execution_profiles
    @test !verify_real_solution(soft, Dict("x"=>0, "c"=>0)).feasible
    soft_slide = fixture("<array id=\"x\" type=\"real\" size=\"[3]\">[0,0]</array><var id=\"c\">0 7 14</var>",
        """
        <slide type="soft" violationCost="7"><list>x[]</list>
          <intension>lt(%0,%1)</intension><cost>c</cost>
        </slide>
        """, "<objectives><minimize>c</minimize></objectives>")
    soft_slide = parse_instance(write_instance(soft_slide; preserve_structure=false))
    sliding_cost = solve_real(soft_slide; time_limit_sec=60)
    @test sliding_cost.optimality_proven && sliding_cost.objective_bound == 7
    @test :exact_rational_affine in coverage_entry(:soft_constraints, :real_slide_fixed_penalty_explicit_cost).execution_profiles
    @test verify_real_solution(soft_slide, sliding_cost.assignment).feasible
    @test !verify_real_solution(soft_slide, merge(sliding_cost.assignment, Dict("c"=>14))).feasible
    constant_children = repeat("<intension>eq(0,0)</intension>", 33) *
        repeat("<intension>eq(0,1)</intension>", 31)
    counted = fixture("<var id=\"x\" type=\"real\">[0,0]</var><var id=\"n\">0..64</var>",
        "<and type=\"soft\">$constant_children<cost>n</cost></and>",
        "<objectives><minimize>n</minimize></objectives>")
    counted_result = solve_real(counted; max_rows=80, max_branches=1, time_limit_sec=60)
    @test counted_result.optimality_proven && counted_result.objective_bound == 31
    @test verify_real_solution(counted, counted_result.assignment; max_rows=80).feasible
    @test !verify_real_solution(counted, Dict("x"=>0, "n"=>30); max_rows=80).feasible
    circular = fixture("""
        <array id="x" type="real" size="[3]" startIndex="1">[0,4]</array>
        <array id="y" type="real" size="[2]" startIndex="5">[0,8]</array>
        <var id="b">0..1</var>
        """, """
        <intension>and(eq(x[1],1),eq(x[2],2),eq(x[3],2),eq(b,1))</intension>
        <slide circular="true" reifiedBy="b">
          <list collect="2">x[]</list><list offset="3">y[]</list>
          <intension>eq(add(%0,%1),%2)</intension>
        </slide>
        """)
    roundtrip_circular = parse_instance(write_instance(circular; preserve_structure=false))
    circular_result = solve_real(roundtrip_circular; time_limit_sec=60)
    @test circular_result.assignment == Dict("x[1]"=>1, "x[2]"=>2, "x[3]"=>2, "y[5]"=>3, "y[6]"=>4, "b"=>1)
    @test verify_real_solution(roundtrip_circular, circular_result.assignment).feasible
    @test :exact_rational_affine in coverage_entry(:slide, :real_reified_circular_multiple_lists).execution_profiles
    @test !verify_real_solution(roundtrip_circular, merge(circular_result.assignment, Dict("y[5]"=>5))).feasible
    # Outcomes for (predicate, flag) = (false,0), (false,1), (true,0), (true,1).
    for (attribute, variant, expected) in (
        ("reifiedBy", :real_affine_full, (true, false, false, true)),
        ("hreifiedFrom", :real_affine_from, (true, false, true, true)),
        ("hreifiedTo", :real_affine_to, (true, true, false, true)))
        entry = coverage_entry(:reification, variant)
        @test entry.verify_assignment && :exact_rational_affine in entry.execution_profiles
        body = "<and><sum $attribute=\"b[0]\"><list>x</list><condition>(gt,0)</condition></sum><intension>ge(x,0)</intension></and>"
        model = fixture("<var id=\"x\" type=\"real\">[0,1]</var><array id=\"b\" size=\"[1]\">0..1</array>", body)
        roundtrip = parse_instance(write_instance(model; preserve_structure=false))
        for b in 0:1, x in 0:1
            @test verify_real_solution(roundtrip, Dict("x" => x, "b[0]" => b)).feasible ==
                expected[2 * x + b + 1]
        end
        invalid = fixture("<var id=\"x\" type=\"real\">[0,1]</var><array id=\"b\" size=\"[1]\">0..2</array>", body)
        @test_throws ArgumentError solve_real(invalid; time_limit_sec=60)
    end
    for (operator, variant, expected) in (("xor", :real_affine_xor, values -> isodd(sum(values))),
        ("iff", :real_affine_iff, allequal)),
        inverted in (false, true)
        entry = coverage_entry(:intension, variant)
        @test entry.verify_assignment && :exact_rational_affine in entry.execution_profiles
        predicate = "$operator(gt(x,0),gt(y,0),gt(z,0))"
        inverted && (predicate = "not($predicate)")
        model = fixture(bits, "<intension>$predicate</intension>")
        roundtrip = parse_instance(write_instance(model; preserve_structure = false))
        for values in Iterators.product(0:1, 0:1, 0:1)
            @test verify_real_solution(roundtrip, Dict(zip(("x", "y", "z"), values))).feasible ==
                (expected(values) != inverted)
        end
        result = solve_real(roundtrip; time_limit_sec = 60)
        @test verify_real_solution(roundtrip, result.assignment).feasible
    end
    variables = "<var id=\"x\" type=\"real\">[0,2]</var><var id=\"y\" type=\"real\" as=\"x\"/>"
    objective = "<objectives><minimize>x</minimize></objectives>"
    body = """
        <sum><list>x y</list><condition>(eq,1/3)</condition></sum>
        <sum><list>x y</list><coeffs>1 -1</coeffs><condition>(in,[1/9,0.5[)</condition></sum>
        """
    original = fixture(variables, body, objective)
    expanded = write_instance(original; preserve_structure = false)
    model = parse_instance(expanded)
    @test write_instance(model; preserve_structure = false) == expanded
    result = solve_real(model; time_limit_sec = 60)
    @test result.optimality_proven && result.bound_proven && result.status === :optimal
    @test result.objective_value == result.objective_bound == 2//9
    @test result.assignment == Dict("x" => 2//9, "y" => 1//9)
    @test verify_real_solution(model, result.assignment) == (; feasible = true, objective_value = 2//9)
    @test !verify_real_solution(model, Dict("x" => 2/9, "y" => 1/9)).feasible
    @test solve_real(model; max_pairs = 0, time_limit_sec = 60).status === :pair_limit
    @test solve_real(model; time_limit_sec = 0).status === :time_limit

    open_domain = "<var id=\"x\" type=\"real\">]0,1] [2,3]</var>"
    open_result = solve_real(fixture(open_domain, "", objective); time_limit_sec = 60)
    @test open_result.status === :infimum && open_result.bound_proven && !open_result.optimality_proven
    @test open_result.objective_bound == 0 && open_result.objective_value > 0
    @test open_result.visited == open_result.search_space == 2
    partial = solve_real(fixture(open_domain, "", objective); max_branches = 1, time_limit_sec = 60)
    @test partial.status === :branch_limit && !partial.bound_proven && partial.objective_bound === nothing
    @test partial.assignment == open_result.assignment
    @test solve_real(fixture("<var id=\"x\" type=\"real\">]0,1[</var>", "",
        "<objectives><maximize>x</maximize></objectives>"); time_limit_sec = 60).status === :supremum
    free = "<var id=\"x\" type=\"real\">]-infinity,+infinity[</var>"
    unbounded = solve_real(fixture(free, "<intension>lt(x,1/3)</intension>", objective); time_limit_sec = 60)
    @test unbounded.status === :unbounded && unbounded.unbounded_proven && !unbounded.optimality_proven
    conflict = "<intension>and(lt(x,2/3),ge(x,2/3))</intension>"
    @test solve_real(fixture(free, conflict); time_limit_sec = 60).infeasibility_proven
    @test solve_real(fixture("<var id=\"x\" type=\"real\"/>"); time_limit_sec = 60).infeasibility_proven
    @test_throws ArgumentError solve_real(fixture(free, "<intension>eq(mul(x,x),2)</intension>"))
    @test_throws ArgumentError solve_real(fixture("<var id=\"x\" type=\"real\">[0,1] [1,2]</var>"))

    both = fixture(variables, "<intension>or(and(gt(x,1/3),eq(y,1)),and(eq(x,1/3),eq(y,0)))</intension>", objective)
    optimum = solve_real(both; time_limit_sec = 60)
    @test optimum.status === :optimal && optimum.objective_value == 1//3
    @test optimum.assignment == Dict("x" => 1//3, "y" => 0)
    incomplete = solve_real(both; max_branches = 1, time_limit_sec = 60)
    @test incomplete.status === :branch_limit && incomplete.visited == 1 && !incomplete.bound_proven
    @test !isnothing(incomplete.assignment) && incomplete.objective_value > 1//3
    holes = fixture("<var id=\"x\" type=\"real\">[0,1]</var>",
        "<sum><list>x</list><condition>(notin,[0,1/2])</condition></sum>", objective)
    strict = solve_real(holes; time_limit_sec = 60)
    @test strict.status === :infimum && strict.objective_bound == 1//2
    @test !verify_real_solution(holes, Dict("x" => 1//2)).feasible

    arrays = """
       <array id="a" type="real" size="[2]" startIndex="2">
         <domain for="a[2]">[1/3,1/3]</domain><domain for="others">[0.25,0.25]</domain>
       </array><array id="b" type="real" size="[2]" startIndex="5" as="a"/>
       """
    model = fixture(arrays, "<intension><function>eq(fdiv(add(a[2],b[5]),2),1/3)</function></intension>",
        "<objectives><maximize type=\"sum\"><list>b[]</list><coeffs>1/2 2.0</coeffs></maximize></objectives>")
    result = solve_real(model; time_limit_sec = 60)
    @test result.status === :optimal && result.objective_value == 2//3
    @test result.assignment == Dict("a[2]" => 1//3, "a[3]" => 1//4, "b[5]" => 1//3, "b[6]" => 1//4)
end

@testitem "XCSP3 real elimination agrees with an independent rational polygon oracle" tags=[:real_affine, :solver] begin
    using XCSP3

    literal(x::Rational) = "$(numerator(x))/$(denominator(x))"
    fixed = [(1//1, 0//1, 2//1), (-1//1, 0//1, 0//1), (0//1, 1//1, 2//1), (0//1, -1//1, 0//1)]
    for b in (-2//3, 1//3, 7//3), d in (-3//2, 0//1, 2//1), sense in ("minimize", "maximize")
        rows = [fixed; [(1//1, 2//3, b), (-1//1, 3//5, d)]]
        objective(x, y) = 3x/7 - 5y/11
        vertices = Rational{Int}[]
        for i in 1:length(rows)-1, j in i+1:length(rows)
            a, c, rhs = rows[i]
            e, f, bound = rows[j]
            det = a*f - c*e
            iszero(det) && continue
            x, y = (rhs*f - c*bound)/det, (a*bound - rhs*e)/det
            all(alpha*x + beta*y <= gamma for (alpha, beta, gamma) in rows) && push!(vertices, objective(x, y))
        end
        model = parse_instance("""
            <instance type="NCOP"><variables><var id="x" type="real">[0,2]</var>
              <var id="y" type="real">[0,2]</var></variables>
              <constraints><sum><list>x y</list><coeffs>1 2/3</coeffs><condition>(le,$(literal(b)))</condition></sum>
                <sum><list>x y</list><coeffs>-1 3/5</coeffs><condition>(le,$(literal(d)))</condition></sum></constraints>
              <objectives><$sense type="sum"><list>x y</list><coeffs>3/7 -5/11</coeffs></$sense></objectives>
            </instance>
            """)
        result = solve_real(model; time_limit_sec = 60)
        if isempty(vertices)
            @test result.infeasibility_proven
        else
            best = sense == "minimize" ? minimum(vertices) : maximum(vertices)
            @test result.optimality_proven && result.objective_bound == result.objective_value == best
            @test verify_real_solution(model, result.assignment).feasible
        end
    end
end
