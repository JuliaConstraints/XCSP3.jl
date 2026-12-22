function _adhoc_arguments(element)
    children = element.children
    isempty(element.text) && !isempty(children) && first(children).tag == "form" ||
        throw(ArgumentError("XCSP3 adhoc requires a form before its arguments"))
    header = first(children)
    isempty(header.children) && isempty(header.attributes) ||
        throw(ArgumentError("XCSP3 adhoc form must be an identifier"))
    has_note = length(children) >= 2 && children[2].tag == "note"
    if has_note
        note = children[2]
        isempty(note.children) && isempty(note.attributes) ||
            throw(ArgumentError("XCSP3 adhoc note must be text"))
    end
    return (; form=header.text, note=has_note ? children[2].text : nothing,
        payload=children[(has_note ? 3 : 2):end])
end

function _validate_adhoc(arguments)
    _is_language_state(arguments.form) ||
        throw(ArgumentError("XCSP3 adhoc form must be an identifier"))
    (isnothing(arguments.note) || arguments.note isa AbstractString) &&
        all(child -> child isa CoreElement && !(child.tag in ("form", "note")), arguments.payload) ||
        throw(ArgumentError("invalid XCSP3 adhoc note or argument"))
    return nothing
end

function _write_adhoc!(io, arguments)
    _write_child!(io, "form", _xml_escape(arguments.form))
    if !isnothing(arguments.note)
        _write_child!(io, "note", _xml_escape(arguments.note))
    end
    for child in arguments.payload
        println(io, "    ", _element_xml(child))
    end
    return nothing
end

_bind_adhoc_constraint(constraint, forms, expand_list) = constraint

function _window_has_adhoc(constraint::CoreConstraint)
    constraint.semantic === :adhoc && return true
    children = get(constraint.arguments, :children, ())
    return any(_window_has_adhoc, children)
end
_window_has_adhoc(::AbstractConstraint) = false

function _bind_adhoc_window(template, compiled, parameters, forms, expand_list)
    _window_has_adhoc(compiled) || return (; template, compiled)
    bound = _bind_adhoc_constraint(compiled, forms, expand_list)
    _window_has_adhoc(bound) &&
        throw(ArgumentError("XCSP3 adhoc window handler must return a fully expanded constraint"))
    # Export the built-in template with the original positional notation.
    xml = write_core_constraints((bound,))
    positions = Dict(name => "%$(index - 1)" for (index, name) in enumerate(parameters))
    restored = replace(xml, r"[A-Za-z_][A-Za-z_0-9]*" => token -> get(positions, token, token))
    _window_parameter_arity(restored) == length(parameters) ||
        throw(ArgumentError("XCSP3 adhoc window handler must preserve the positional parameters"))
    root = EzXML.root(_parse_xml(restored; huge=true))
    child = only(EzXML.elements(root))
    _contains_window_constraint(child) &&
        throw(ArgumentError("XCSP3 adhoc window handler cannot introduce a nested window"))
    element = _core_element(child)
    if haskey(template.attributes, "violable")
        element.attributes["violable"] = template.attributes["violable"]
    end
    return (; template=element, compiled=bound)
end

function _bind_adhoc_constraint(constraint::CoreConstraint, forms, expand_list)
    if constraint.semantic === :adhoc
        hasproperty(constraint.arguments, :form) ||
            throw(ArgumentError("unsupported XCSP3 adhoc wrapper"))
        validate_core_constraint(constraint)
        (; form, payload) = constraint.arguments
        haskey(forms, form) || throw(ArgumentError("XCSP3 adhoc form $form is not registered"))
        handler = forms[form]
        arguments = deepcopy(payload)
        applicable(handler, arguments, expand_list) ||
            throw(ArgumentError("XCSP3 adhoc handler $form must accept the argument elements and list expander"))
        replacement = handler(arguments, expand_list)
        replacement isa CoreConstraint && replacement.semantic !== :adhoc &&
            haskey(CORE_SEMANTIC_TO_TAG, replacement.semantic) ||
            throw(ArgumentError("XCSP3 adhoc handler $form must return a built-in CoreConstraint"))
        attributes = merge(replacement.attributes, constraint.attributes)
        id = isnothing(constraint.id) ? replacement.id : constraint.id
        result = CoreConstraint(id, replacement.semantic, replacement.arguments, attributes)
        validate_core_constraint(result)
        return result
    elseif constraint.semantic in _LOGICAL_CONSTRAINTS && hasproperty(constraint.arguments, :children)
        children = [_bind_adhoc_constraint(child, forms, expand_list) for child in constraint.arguments.children]
        return CoreConstraint(constraint.id, constraint.semantic, (; children), constraint.attributes)
    elseif constraint.semantic === :slide && hasproperty(constraint.arguments, :compiled)
        args = constraint.arguments
        window = _bind_adhoc_window(args.template, args.compiled, args.parameters, forms, expand_list)
        return CoreConstraint(constraint.id, :slide, merge(args, window), constraint.attributes)
    elseif constraint.semantic === :seqbin && hasproperty(constraint.arguments, :hard)
        args = constraint.arguments
        bind(window) = merge(window, _bind_adhoc_window(window.template, window.compiled,
            window.parameters, forms, expand_list))
        return CoreConstraint(constraint.id, :seqbin,
            merge(args, (; hard=bind(args.hard), soft=bind(args.soft))), constraint.attributes)
    end
    return constraint
end

"""
    bind_adhoc(instance, forms)

Return an instance with named XCSP3 `adhoc` constraints replaced by built-in
constraints supplied by the application. Each string key in `forms` names a
handler called as `handler(payload, expand_list)`. The payload contains the
form-specific XML elements in order and `expand_list(text)` expands compact
scalar variable selectors. A handler returns one `CoreConstraint`, which may
be a logical form. The source constraint ID and attributes are preserved.

Binding visits top-level constraints, expanded groups, logical children and
window templates. A handler for a window template receives symbolic variable
names for its positional parameters and must preserve their references.
Write the bound instance with `preserve_structure=false` to export the
replacement constraints. Retain the original instance to exchange the
form-specific payload.
"""
function bind_adhoc(instance::Instance, forms::AbstractDict)
    layouts = _solution_array_layouts(instance)
    function expand_list(text)
        names = _parsed_scalar_list(text, layouts)
        isnothing(names) && throw(ArgumentError("expected an XCSP3 scalar variable list"))
        return names
    end
    constraints = AbstractConstraint[_bind_adhoc_constraint(constraint, forms, expand_list)
        for constraint in instance.constraints]
    return Instance(; instance.format, instance.type, instance.variables, constraints,
        instance.objectives, instance.annotations)
end

@testitem "XCSP3 adhoc exchange and explicit application binding" tags=[:full, :adhoc] begin
    using XCSP3

    xml = """
    <instance format="XCSP3" type="CSP">
      <variables><array id="x" size="[2]">0..1</array></variables>
      <constraints><adhoc id="ordered" class="sample"><form>demoOrder</form><note>A &amp; B</note>
        <scope>x[]</scope><options><strict>yes</strict></options>
      </adhoc></constraints>
    </instance>
    """
    original = parse_instance(xml)
    function handler(payload, expand_list)
        @test [element.tag for element in payload] == ["scope", "options"]
        @test only(payload[2].children).text == "yes"
        left, right = expand_list(payload[1].text)
        expression = parse_expression("lt($left,$right)")
        return CoreConstraint(nothing, :intension, (; expression, wrapped=false))
    end
    forms = Dict("demoOrder" => handler)
    for model in (original, parse_instance(write_instance(original; preserve_structure=false)),
        parse_instance_json(write_instance_json(original; preserve_structure=false)))
        constraint = only(model.constraints)
        @test constraint.semantic === :adhoc
        @test constraint.arguments.note == "A & B"
        bound = bind_adhoc(model, forms)
        @test only(bound.constraints).id == "ordered"
        @test only(bound.constraints).attributes["class"] == "sample"
        @test only(model.constraints).semantic === :adhoc
        replayed = parse_instance(write_instance(bound; preserve_structure=false))
        @test solve_integer(replayed; time_limit_sec=60).assignment == Dict("x[0]"=>0, "x[1]"=>1)
    end
    @test_throws ArgumentError bind_adhoc(original, Dict())
    @test_throws ArgumentError bind_adhoc(original, Dict("demoOrder" => (_, _) -> true))
    @test_throws ArgumentError parse_instance(replace(xml, "<form>demoOrder</form>" => ""))
    @test_throws ArgumentError parse_instance(replace(xml, "demoOrder" => "two words"))

    template(form; soft=false) = "<adhoc$(soft ? " violable=\"true\"" : "")><form>$form</form><scope>%0 %1</scope></adhoc>"
    forms = Dict(form => ((payload, expand) -> begin
        left, right = expand(only(payload).text)
        CoreConstraint(nothing, :intension,
            (; expression=parse_expression("$operator($left,$right)"), wrapped=false))
    end) for (form, operator) in (("ordered", "lt"), ("same", "eq")))
    for constraint in (
        "<slide><list>x[]</list>$(template("ordered"))</slide>",
        "<seqbin><list>x[]</list>$(template("ordered"))$(template("same"; soft=true))<number>2</number></seqbin>",
    )
        source = parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><array id="x" size="[3]">0..2</array></variables>
              <constraints>$constraint</constraints>
            </instance>
            """)
        json = parse_instance_json(write_instance_json(source; preserve_structure=false))
        @test_throws ArgumentError bind_adhoc(json, Dict())
        drop_parameter(payload, expand) = begin
            left = first(expand(only(payload).text))
            CoreConstraint(nothing, :intension,
                (; expression=parse_expression("eq($left,0)"), wrapped=false))
        end
        @test_throws ArgumentError bind_adhoc(json, merge(forms, Dict("ordered"=>drop_parameter)))
        bound = bind_adhoc(json, forms)
        expanded = write_instance(bound; preserve_structure=false)
        @test !occursin("<adhoc", expanded)
        @test occursin("<adhoc", write_instance(source; preserve_structure=false))
        for model in (bound, parse_instance(expanded))
            @test solve_integer(model; time_limit_sec=60).assignment == Dict("x[0]"=>0, "x[1]"=>1, "x[2]"=>2)
        end
    end
end
