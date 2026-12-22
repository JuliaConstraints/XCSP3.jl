@testset "Count target domains agree with enumeration" begin
    for (operator, compare) in ((:lt,<), (:le,<=), (:gt,>), (:ge,>=), (:eq,==), (:ne,!=))
        for values in ([0], [1], [0,2], [1,2,4]), count in 0:4
            condition = (; operator, target="z")
            domains = Dict("z"=>XCSP3.Domain(values))
            @test XCSP3._count_target_possible(condition, count, domains, Returns(nothing)) ==
                any(z -> compare(count,z), values)
        end
    end
    function reachable(list, op, target, values, domain)
        xml = "<constraints><count><list>$list</list><values>$values</values><condition>($op,$target)</condition></count></constraints>"
        constraint = only(parse_core_constraints(xml))
        XCSP3._count_refutation_counts(constraint, Dict("x"=>XCSP3.Domain(domain)), Returns(nothing))
    end
    @test reachable("x 1", "eq", 0, 1, [1]) == [2]
    @test isnothing(reachable("x x", "lt", "x", 1, [0,1]))
    @test isnothing(reachable("x x", "eq", "x", 1, [0,1]))
    @test isnothing(reachable("x x", "eq", "x", 2, [2]))
end

@testset "Constant difference bounds distinguish strict inequalities" begin
    zero_row = XCSP3._real_constant(0)
    for (op, feasible) in ((:lt,false), (:le,true))
        row = only(only(XCSP3._real_comparison(op, zero_row)))
        edge = XCSP3._integer_difference_edge(row)
        @test isnothing(edge) == feasible
    end
end
