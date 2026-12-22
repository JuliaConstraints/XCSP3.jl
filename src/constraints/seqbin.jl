function _seqbin_template(node, arrays, parameters)
    template = _core_element(node)
    bare = CoreElement(template.tag, filter(pair -> first(pair) != "violable", template.attributes),
        template.text, template.children)
    xml, marker = _mask_template_columns(node, _element_xml(bare))
    _window_parameter_arity(xml) == 2 || throw(DimensionMismatch("seqbin templates must use two parameters"))
    return (; template, parameters, compiled = _compile_window_template(xml, parameters, arrays, marker))
end

function _parse_seqbin(node, arrays)
    children = EzXML.elements(node)
    length(children) == 4 && isempty(_direct_text(node)) ||
        throw(ArgumentError("seqbin requires a list, two binary templates and a number"))
    list_node, hard, soft, number_node = children
    EzXML.nodename(list_node) == "list" && EzXML.nodename(number_node) == "number" ||
        throw(ArgumentError("seqbin requires a leading list and a trailing number"))
    all(child -> !EzXML.haselement(child) && iszero(EzXML.countattributes(child)), (list_node, number_node)) ||
        return (element = _core_element(node),)
    for operand in (hard, soft)
        tag = EzXML.nodename(operand)
        tag in ("seqbin", "slide", "group") && throw(ArgumentError("seqbin requires binary constraint templates"))
        haskey(CORE_TAG_TO_SEMANTIC, tag) || return (element = _core_element(node),)
    end
    !haskey(hard, "violable") && get(_attributes(soft), "violable", "") == "true" ||
        throw(ArgumentError("only the second seqbin template must carry violable=\"true\""))
    list = _parsed_scalar_list(EzXML.nodecontent(list_node), arrays)
    isnothing(list) && return (element = _core_element(node),)
    text = strip(EzXML.nodecontent(number_node))
    number = _is_scalar_reference(text) ? String(text) : _parse_integer_literal(text)
    parameters = _window_parameter_names(string(hard) * string(soft), 2)
    return (; list, hard = _seqbin_template(hard, arrays, parameters),
        soft = _seqbin_template(soft, arrays, parameters), number)
end

function _validate_seqbin(arguments)
    length(arguments.list) >= 2 && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("seqbin requires two or more scalar variables"))
    (_is_xcsp_integer(arguments.number) || _is_scalar_reference(arguments.number)) ||
        throw(ArgumentError("seqbin number must be an integer or scalar variable"))
    arguments.hard.parameters == arguments.soft.parameters ||
        throw(ArgumentError("seqbin templates must use the same parameter bindings"))
    !haskey(arguments.hard.template.attributes, "violable") &&
        get(arguments.soft.template.attributes, "violable", "") == "true" ||
        throw(ArgumentError("only the second seqbin template must carry violable=\"true\""))
    for template in (arguments.hard, arguments.soft)
        length(template.parameters) == 2 && allunique(template.parameters) ||
            throw(ArgumentError("seqbin templates must use two parameters"))
        validate_core_constraint(template.compiled)
    end
    return nothing
end

@testitem "XCSP3 integer seqbin and reified slide windows" tags=[:full, :logic, :slide] begin
    using XCSP3
    instance(body; controls = "0..1") = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><array id="x" size="[3]">0..1</array>
            <array id="b" size="[2]">$controls</array><var id="z">-1..3</var>
          </variables><constraints>$body</constraints>
        </instance>
        """)
    names = ["x[0]", "x[1]", "x[2]", "b[0]", "b[1]", "z"]
    seqbin = """
       <seqbin id="pairs"><list>x[]</list><intension>ne(%0,%1)</intension>
         <intension violable="true">lt(%0,%1)</intension><number>z</number></seqbin>
       """
    source = instance(seqbin)
    form = only(source.constraints)
    @test validate_core_constraint(form)
    @test semantic_id(form) === :seqbin
    @test form.arguments.list == names[1:3]
    xml = write_core_constraints([form])
    @test write_core_constraints(parse_core_constraints(xml)) == xml
    generated = CoreConstraint("authored", :seqbin, form.arguments)
    @test only(parse_core_constraints(write_core_constraints([generated]))).id == "authored"
    for (a, b, c, z) in Iterators.product(0:1, 0:1, 0:1, -1:3)
        result = IntegerSolution(:solution, names, [a, b, c, 0, 0, z])
        @test verify_solution(source, result).feasible ==
            (a != b && b != c && z == Int(a >= b) + Int(b >= c))
    end
    @test solve_integer(instance(replace(seqbin, ">z</number>" => ">0</number>")); time_limit_sec = 30).infeasibility_proven
    @test solve_integer(instance(replace(seqbin, ">z</number>" => ">1</number>")); time_limit_sec = 30).status == :feasible
    @test_throws ArgumentError instance(replace(seqbin, " violable=\"true\"" => ""))
    @test_throws ArgumentError solve_integer(instance(replace(seqbin, ">z</number>" => ">absent</number>"));
        max_assignments = 0)
    @test_throws ArgumentError instance("<group>$seqbin<args>x[0] x[1]</args></group>")
    @test_throws DimensionMismatch instance(replace(seqbin, "lt(%0,%1)" => "eq(%0,1)"))
    @test_throws ArgumentError instance(replace(seqbin, "<list>x[]</list>" => "<list>x[0]</list>"))
    hard_table = replace(seqbin, "<intension>ne(%0,%1)</intension>" =>
        "<extension><list>%0 %1</list><supports>(0,1)(1,0)</supports></extension>")
    @test verify_solution(instance(hard_table), IntegerSolution(:solution, names, [0,1,0,0,0,1])).feasible

    slide = """
       <slide><list collect="2">x[]</list><list>b[]</list>
         <intension reifiedBy="%2">lt(%0,%1)</intension>
       </slide>
       """
    sliding = instance(slide)
    slide_xml = write_core_constraints(sliding.constraints)
    @test write_core_constraints(parse_core_constraints(slide_xml)) == slide_xml
    @test verify_solution(sliding, IntegerSolution(:solution, names, [0,1,0,1,0,0])).feasible
    @test !verify_solution(sliding, IntegerSolution(:solution, names, [0,1,0,1,1,0])).feasible
    @test_throws ArgumentError solve_integer(instance(slide; controls = "0..2"); max_assignments = 0)
    mixed = instance("""
       <slide><list>x[]</list><and><clause>%0</clause><not><clause>%1</clause></not></and></slide>
       """)
    @test solve_integer(mixed; time_limit_sec = 30).infeasibility_proven
end

@testitem "XCSP3 seqbin hard windows prune integer search" tags=[:full, :logic, :slide] begin
    using XCSP3
    xml = """
        <instance format="XCSP3" type="COP">
          <variables><array id="x" size="[12]">0..1</array><var id="z">-1..11</var></variables>
          <constraints><seqbin><list>x[]</list>
            <extension><list>%0 %1</list><supports>(0,1)(1,0)</supports></extension>
            <intension violable="true">lt(%0,%1)</intension><number>z</number>
          </seqbin></constraints>
          <objectives><minimize>add(mul(2,z),x[0])</minimize></objectives>
        </instance>
        """
    instance = parse_instance(xml)
    result = solve_integer(instance; max_assignments=512, time_limit_sec=60)
    @test result.optimality_proven && result.objective_value == 10
    @test result.search_space == 53248
    @test result.visited < 512
    @test verify_integer_assignment(instance, result.assignment; objective_value=10)
    impossible = parse_instance(replace(xml, "<number>z</number>" => "<number>0</number>"))
    @test solve_integer(impossible; max_assignments=512, time_limit_sec=60).infeasibility_proven
    satisfaction = parse_instance(replace(xml, "type=\"COP\"" => "type=\"CSP\"", "[12]" => "[2]",
        "<objectives><minimize>add(mul(2,z),x[0])</minimize></objectives>" => "", "lt(%0,%1)" => "ne(%0,%1)"))
    first_witness = solve_integer(satisfaction; max_assignments=32, time_limit_sec=60)
    @test first_witness.status === :feasible
    @test first_witness.assignment == Dict("x[0]" => 1, "x[1]" => 0, "z" => 0)

    alias = """
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0</var><var id="flag">0..1</var></variables>
          <constraints><seqbin><list>x x</list>
            <intension reifiedBy="flag">ne(%0,%1)</intension>
            <intension violable="true">lt(%0,%1)</intension><number>1</number>
          </seqbin></constraints>
        </instance>
        """
    with_control = solve_integer(parse_instance(alias); max_assignments=2, time_limit_sec=60)
    @test with_control.status === :feasible && with_control.assignment["flag"] == 0
    fixed = parse_instance(replace(alias, " reifiedBy=\"flag\"" => ""))
    fixed_result = solve_integer(fixed; max_assignments=1, time_limit_sec=60)
    @test fixed_result.infeasibility_proven && fixed_result.visited == 1
end

function _write_seqbin!(io, arguments)
    _write_child!(io, "list", _token_list(arguments.list))
    println(io, "    ", _element_xml(arguments.hard.template))
    println(io, "    ", _element_xml(arguments.soft.template))
    _write_child!(io, "number", _xml_escape(arguments.number))
    return nothing
end

function _seqbin_windows(visit, arguments)
    names = Dict{String,String}()
    for i in 1:length(arguments.list)-1
        names[arguments.hard.parameters[1]] = arguments.list[i]
        names[arguments.hard.parameters[2]] = arguments.list[i+1]
        visit(names)
    end
    return nothing
end

_compiled_seqbin_windows(visit, arguments) =
    _compiled_windows(visit, arguments, _seqbin_windows, (arguments.hard.compiled, arguments.soft.compiled))

function _satisfies_seqbin(arguments, assignment, domains)
    valid = true
    violations = 0
    _compiled_seqbin_windows(arguments) do names, hard, soft
        local_assignment = _SlideLookup(assignment, names)
        local_domains = isnothing(domains) ? nothing : _SlideLookup(domains, names)
        valid &= _verify_core_constraint(hard, local_assignment, local_domains)
        violations += !_verify_core_constraint(soft, local_assignment, local_domains)
    end
    number = arguments.number
    return valid && violations == (_is_xcsp_integer(number) ? number : _assigned_integer(assignment, number))
end
