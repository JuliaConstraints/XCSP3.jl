@testset "Projection comparison regression coverage" begin
    let
        fixture = function (variables, body)
            """<instance format="XCSP3" type="CSP"><variables>$variables</variables><constraints>$body</constraints></instance>"""
        end
        check_case = function (name, variables, body, expected)
            xml = fixture(variables, body)
            @testset "$name" begin
                for profile in (:moi_affine, :jump_affine)
                    @test check_projection(parse_instance(xml), profile) == expected
                end
            end
        end

        binary = "<var id=\"x\">0..1</var><var id=\"y\">0..1</var>"
        flag = "<var id=\"f\">0..1</var>"
        quad = "<var id=\"x\">0..1</var><var id=\"y\">0..1</var>" *
            "<var id=\"z\">0..1</var><var id=\"w\">0..1</var>"
        fixed_quad = "<var id=\"x\">0..0</var><var id=\"y\">0..1</var>" *
            "<var id=\"z\">0..1</var><var id=\"w\">0..1</var>"

        @testset "Instantiation and literal membership boundaries" begin
            check_case("instantiation value outside the declared domain",
                "<var id=\"x\">0..1</var>",
                "<instantiation><list>x</list><values>2</values></instantiation>", 2)
            check_case("empty literal membership is infeasible",
                "<var id=\"x\">0..1</var>",
                "<sum><list>x</list><condition>(in,set(2))</condition></sum>", 2)
            check_case("multiple literal memberships use selectors",
                "<var id=\"x\">0..2</var>",
                "<sum><list>x</list><condition>(in,set(0,2))</condition></sum>", 3)
        end

        @testset "Affine window comparisons" begin
            for operator in ("lt", "le", "gt", "ge")
                check_case("distance comparison $operator", binary * flag,
                    "<intension reifiedBy=\"f\">$operator(dist(x,y),1)</intension>", 8)
            end
            @testset "distance equality is not an affine predicate" begin
                instance = parse_instance(fixture(binary * flag,
                    "<intension reifiedBy=\"f\">eq(dist(x,y),1)</intension>"))
                @test_throws ArgumentError XCSP3.moi_model(instance; profile=:moi_affine)
            end
            check_case("literal and affine expression operands",
                "<var id=\"x\">0..2</var>" * flag,
                "<intension reifiedBy=\"f\">ge(add(x,1),2)</intension>", 6)
            check_case("slide lookup for affine expression operands", binary,
                "<slide><list>x y</list><intension>ge(add(%0,1),2)</intension></slide>", 4)
        end

        @testset "Tuple and convex allDifferent comparisons" begin
            check_case("tuple exception outside a variable domain", quad,
                "<allDifferent><list>x y</list><list>z w</list><except>(2,0)</except></allDifferent>", 16)
            check_case("fixed values contribute to distinct buckets",
                "<var id=\"x\">0..0</var><var id=\"y\">0..1</var>",
                "<allDifferent><list>x y</list></allDifferent>", 2)
            check_case("convex allDifferent without a consecutive window",
                "<var id=\"x\">0..0</var><var id=\"y\">2..2</var>",
                "<allDifferent><list restriction=\"convex\">x y</list></allDifferent>", 1)
            check_case("convex allDifferent with multiple consecutive windows",
                "<var id=\"x\">0..2</var><var id=\"y\">0..2</var>",
                "<allDifferent><list restriction=\"convex\">x y</list></allDifferent>", 9)

            @testset "authored lifted list collections" begin
                constraint = XCSP3.CoreConstraint(nothing, :all_different,
                    (; collections=[["x", "y"], ["z", "w"]], kind=:list, except=nothing))
                instance = XCSP3.Instance(; type="CSP",
                    variables=[XCSP3.IntegerVariable(name, [0, 1]) for name in ("x", "y", "z", "w")],
                    constraints=[constraint])
                @test XCSP3.validate_core_constraint(constraint)
                for profile in (:moi_affine, :jump_affine)
                    @test check_projection(instance, profile) == 16
                end
            end
        end

        @testset "Lifted collection equality and exceptions" begin
            check_case("equal lifted lists with a tuple exception", quad,
                "<allEqual><list>x y</list><list>z w</list><except>(0,0)</except></allEqual>", 16)
            check_case("impossible set exception with a fixed member", fixed_quad,
                "<allEqual><set>x y</set><set>z w</set><except>{1}</except></allEqual>", 8)
            check_case("fixed values in multiset multiplicity differences", fixed_quad,
                "<allEqual><mset>x y</mset><mset>z w</mset></allEqual>", 8)
        end

        @testset "Lexicographic and ordered scalar comparisons" begin
            check_case("lexicographic literals and an intermediate prefix",
                "<var id=\"x\">0..1</var><var id=\"y\">0..1</var><var id=\"z\">0..1</var>",
                "<lex><list>x y z</list><list>0 1 0</list><operator>le</operator></lex>", 8)
            check_case("strictly ordered fixed values are infeasible",
                "<var id=\"x\">0..0</var><var id=\"y\">0..0</var>",
                "<ordered><list>x y</list><operator>lt</operator></ordered>", 1)
            check_case("ordered scalar digits at the radix boundary",
                "<var id=\"x\">1..1</var><var id=\"y\">0 256</var>",
                "<ordered><list>x y</list><operator>le</operator></ordered>", 2)
        end
    end
end
