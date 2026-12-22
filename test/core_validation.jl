@testset "Regular automata across the final-state lookup threshold" begin
    transitions = [("s", i, "q$i") for i in 1:5]
    for n in (3, 4)
        finals = ["q$i" for i in 1:n]
        automaton(states) = CoreConstraint("r", :regular,
            (; list=["x"], transitions, start="s", final=states))
        rule = automaton(finals)
        @test validate_core_constraint(rule)
        @test only(parse_core_constraints(write_core_constraints([rule]))) == rule
        for i in 1:5
            @test satisfies_language_constraint(rule, Dict("x"=>i)) == (i <= n)
        end
        @test_throws ArgumentError validate_core_constraint(automaton([finals[1:end-1]; "unknown"]))
    end
end

@testset "Metadata on standalone constraint evaluators" begin
    for (tag, body, evaluate) in (
            ("slide", "<list>a b</list><intension>lt(%0,%1)</intension>", satisfies_slide),
            ("precedence", "<list>a b</list><values>0 1</values>", satisfies_precedence))
        rule = only(parse_core_constraints(
            "<constraints><$tag id='c' class='group'>$body</$tag></constraints>"))
        @test evaluate(rule, Dict("a"=>0, "b"=>1))
        @test !evaluate(rule, Dict("a"=>1, "b"=>0))
        reified = CoreConstraint(rule.id, rule.semantic, rule.arguments,
            merge(rule.attributes, Dict("reifiedBy"=>"flag")))
        @test_throws ArgumentError evaluate(reified, Dict("a"=>0, "b"=>1, "flag"=>1))
    end
end

@testset "Soft cardinality with interval bounds" begin
    for (measure, penalty) in (("var", 1), ("val", 2))
        instance = parse_instance("""
            <instance format="XCSP3" type="WCSP">
              <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
              <constraints><cardinality type="soft" violationMeasure="$measure">
                <list>x y</list><values>0 1</values><occurs>1..1 1..1</occurs>
              </cardinality></constraints>
            </instance>
            """)
        @test verify_weighted_solution(instance, Dict("x"=>0, "y"=>1), 0)
        @test verify_weighted_solution(instance, Dict("x"=>0, "y"=>0), penalty)
        @test !verify_weighted_solution(instance, Dict("x"=>0, "y"=>0), 0)
    end
end

@testset "Explicit precedence across the unordered-list threshold" begin
    for n in (16, 17)
        names = ["x$i" for i in 1:n]
        order = collect(n:-1:1)
        rule = CoreConstraint("p", :precedence,
            (; list=names, values=order, covered=false, inline=false))
        assignment = Dict(zip(names, order))
        @test satisfies_precedence(rule, assignment)
        assignment[names[end]] = n
        @test satisfies_precedence(rule, assignment)
        complete = CoreConstraint("p", :precedence, merge(rule.arguments, (; covered=true)))
        @test !satisfies_precedence(complete, assignment)
        assignment[names[2]] = n
        @test !satisfies_precedence(rule, assignment)
    end
end

@testset "Relational counts reject fractional targets" begin
    condition = (operator=:eq, target=1.5)
    rule = CoreConstraint("n", :nvalues, (; list=["x", "y"], except=nothing, condition))
    assignment = Dict("x"=>0, "y"=>1)
    @test_throws ArgumentError satisfies_counting(rule, assignment)
    # This evaluator is shared by several families after their own validation.
    @test_throws ArgumentError XCSP3._satisfies_counting_condition(condition, 2, assignment)
end
