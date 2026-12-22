@testset "Set channels and variable offsets" begin
    setvar(name) = "<var id='$name' type='set'><possible>0 1 2</possible></var>"
    instance(vars, body) = parse_instance("<instance format='XCSP3' type='CSP'><variables>$vars</variables><constraints>$body</constraints></instance>")
    bits = "<var id='x'>0..1</var><var id='y'>0..1</var>"
    channel = instance(bits * setvar("xcspSetMember"),
        "<channel><list startIndex='1'>x y</list><value>xcspSetMember</value></channel>")
    for x in 0:1, y in 0:1, mask in 0:7
        members = Set(i for i in 0:2 if !iszero(mask & (1 << i)))
        assignment = Dict("x"=>x, "y"=>y, "xcspSetMember"=>members)
        @test verify_set_solution(channel, assignment) == (mask == 2x + 4y)
    end
    inverse = instance(join(setvar.(["a","b","c","d"])),
        "<channel><list>a b</list><list startIndex='1'>c d</list></channel>")
    assignment = Dict("a"=>Set([1]), "b"=>Set([2]), "c"=>Set([0]), "d"=>Set([1]))
    @test verify_set_solution(inverse, assignment)
    push!(assignment["a"], 0)
    @test !verify_set_solution(inverse, assignment)
    variables = join(setvar.(["a","b","c"]))
    for model in (channel, inverse,
            instance(variables, "<element><list>a b</list><value>c</value></element>"),
            instance(variables, "<ordered><list>a b</list><operator>supseq</operator></ordered>"),
            instance(variables, "<allIntersecting><list>a b</list><condition>(notin,1..2)</condition></allIntersecting>"))
        answer = solve_set(model; max_assignments=1_000_000, time_limit_sec=60)
        @test answer.status === :feasible
        @test !isnothing(answer.assignment) && verify_set_solution(model, answer.assignment)
    end
end

@testset "Partial set witnesses retain reified operands" begin
    membership = XCSP3._SetRelation(:set_bool_channel, ["x","y"], (; first_index=1, set="s"))
    reified = XCSP3._SetRelation(:set_reified, ["flag"], (; predicate=membership))
    scope = Set{String}()
    domains = Dict(name=>0:1 for name in ("x","y","flag","s","unused"))
    XCSP3._set_witness_scope!(scope, reified, domains)
    @test scope == Set(["x","y","flag","s"])
    rule = only(parse_core_constraints("<constraints><allEqual>x y</allEqual></constraints>"))
    @test isnothing(XCSP3._set_relation(rule, Dict(), Dict("s"=>:set), domains, Returns(nothing), 100))
end
