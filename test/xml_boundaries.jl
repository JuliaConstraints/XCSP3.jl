@testset "Nested constraint blocks and hybrid template hygiene" begin
    xml = "<constraints><block><block><allDifferent>x y</allDifferent></block>" *
          "<allEqual>x z</allEqual></block></constraints>"
    @test map(c -> c.semantic, parse_core_constraints(xml)) == [:all_different, :all_equal]
    root(xml) = XCSP3.EzXML.root(XCSP3._parse_xml(xml; huge=true))
    template = root("<extension type='hybrid-1'><list>x y</list><supports>(*,%0)</supports></extension>")
    reserved = "__xcsp3_column_reference__"
    masked, marker = XCSP3._mask_template_columns(template; reserved)
    @test marker == reserved * "_"
    @test !occursin("%0", masked)
    @test XCSP3._restore_template_columns(masked, marker) == string(template)
    @test_throws "unsupported XCSP3 variable element" XCSP3._parse_variable(root("<unknown id='x'>1</unknown>"))
    @test_throws "default domain" XCSP3.VariableArray("x", [2], Dict(), 1)
    heuristic = XCSP3._core_element(root("<random unknown='1'/>"))
    @test_throws "heuristic" XCSP3._annotation_heuristic(heuristic, Dict(), true)
    @test_throws "no <variables>" parse_instance("<instance format='XCSP3' type='CSP'><constraints/></instance>")
end

@testset "Verification profile boundaries" begin
    model = parse_instance("<instance format='XCSP3' type='CSP'><variables><var id='x' type='symbolic'>a b</var></variables><constraints/></instance>")
    @test_throws "unsupported XCSP3 solution variable" XCSP3._read_discrete_solution(:solution, ["y"], "1", nothing, model)
    @test_throws "outside the integer profile" validate_solution(IntegerSolution(:solution, ["x"], [1]); instance=model)
    @test_throws "unsupported integer condition" XCSP3._compare_integer_condition(:unknown, 1, 2)
    @test_throws "unsupported specialized objective" XCSP3._specialized_objective_value(:unknown, [], nothing, Dict())
    domains = Dict("x"=>0:1, "y"=>0:1)
    @test XCSP3._integer_witness_scope(["missing"], nothing, Dict(), domains, Returns(nothing)) == Set(keys(domains))
    untyped = parse_instance("<instance format='XCSP3'><variables><var id='x'>0..1</var></variables><constraints/></instance>")
    @test isempty(parse_instance(write_instance(untyped)).type)
    rule = only(parse_core_constraints("""<constraints><seqbin><list>x y</list>
        <extension><list>%0 %1</list><supports>(0,1)(1,0)</supports></extension>
        <intension violable="true">lt(%0,%1)</intension><number>z</number>
        </seqbin></constraints>"""))
    prepared = XCSP3._prepare_verifiable_constraint(rule)
    @test prepared.arguments.hard.compiled.semantic == :extension
    @test prepared.arguments.soft.compiled.semantic == :intension
end
