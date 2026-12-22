@testset "Integer filter semantics against exhaustive assignments" begin
    function rows(xml, inverted)
        constraint = only(parse_core_constraints("<constraints>$xml</constraints>"))
        XCSP3._integer_real_filter_rows(constraint, Dict("x"=>1, "y"=>2), inverted)
    end
    for (xml, accept) in (
            ("<not><and><intension>gt(x,0)</intension><intension>gt(y,0)</intension></and></not>", (x,y)->!(x>0 && y>0)),
            ("<instantiation><list>x y</list><values>1 2</values></instantiation>", (x,y)->x==1 && y==2),
            ("<sum><list>2 y</list><coeffs>x 1</coeffs><condition>(in,1..3)</condition></sum>", (x,y)->1<=2x+y<=3))
        for inverted in (false,true)
            branches = rows(xml, inverted)
            for x in 0:2, y in 0:2
                possible = any(branch -> all(row -> XCSP3._real_satisfies(row, [x,y]), branch), branches)
                @test possible == xor(accept(x,y), inverted)
            end
        end
    end
    @test_throws XCSP3._NonAffineReal rows("<allDifferent>x y</allDifferent>", false)
    @test_throws XCSP3._NonAffineReal rows("<sum><list>x y</list><coeffs>y x</coeffs><condition>(eq,1)</condition></sum>", false)
end

@testset "Integer preparation and search limits preserve uncertainty" begin
    model = parse_instance("""<instance format="XCSP3" type="CSP">
        <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
        <constraints><seqbin><list>x y</list>
        <extension><list>%0 %1</list><supports>(0,1)(1,0)</supports></extension>
        <intension violable="true">lt(%0,%1)</intension><number>1</number>
        </seqbin></constraints></instance>""")
    plan = XCSP3._prepare_integer_search(model, 10)
    timed = XCSP3._search_integer(plan, Returns(true), time_ns(), 4, 0)
    @test timed.status === :time_limit
    @test timed.visited == 0 && !timed.infeasibility_proven
    limited = XCSP3._search_integer(plan, _ -> throw(XCSP3._RealSearchLimit(:row_limit)), time_ns(), 4, 60)
    @test limited.status === :resource_limit
    @test !limited.infeasibility_proven
end
