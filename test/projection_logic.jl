@testset "Core projection logic and slide windows" begin
    let
        fixture = (variables, body) ->
            """<instance format="XCSP3" type="CSP"><variables>$variables</variables><constraints>$body</constraints></instance>"""
        check_case = function (xml, expected)
            lowered = XCSP3.moi_model(parse_instance(xml); profile=:moi_affine)
            @test only(lowered.profiles) === :moi_affine
            @test lowered.scanned_tuples == 0
            for profile in (:moi_affine, :jump_affine)
                @test check_projection(parse_instance(xml), profile) == expected
            end
        end
        binary3 = "<var id=\"x\">0..1</var><var id=\"y\">0..1</var><var id=\"z\">0..1</var>"
        ternary3 = "<var id=\"x\">0..2</var><var id=\"y\">0..2</var><var id=\"z\">0..2</var>"
        flag = "<var id=\"f\">0..1</var>"

        @testset "Clauses and reification" begin
            cases = [
                ("inline repeated literals and fixed false", fixture(
                    "<var id=\"a\">0..1</var><var id=\"b\">0..1</var><var id=\"c\">0..0</var>",
                    "<clause>a a not(b) c</clause>"), 4),
                ("wrapped repeated negative literals", fixture(
                    "<var id=\"a\">0..1</var><var id=\"b\">0..1</var>",
                    "<clause><list>not(a) not(a) b</list></clause>"), 4),
                ("full reification of an affine sum", fixture(
                    "<var id=\"x\">0..1</var><var id=\"y\">0..1</var>" * flag,
                    "<sum reifiedBy=\"f\"><list>x y</list><coeffs>1 -1</coeffs><condition>(ge,1)</condition></sum>"), 8),
                ("half reification from an intension", fixture(
                    "<var id=\"x\">0..1</var><var id=\"y\">0..1</var>" * flag,
                    "<intension hreifiedFrom=\"f\">lt(x,y)</intension>"), 8),
                ("half reification to an affine sum", fixture(
                    "<var id=\"x\">0..1</var>" * flag,
                    "<sum hreifiedTo=\"f\"><list>x</list><condition>(eq,1)</condition></sum>"), 4),
                ("fixed true controller", fixture(
                    "<var id=\"x\">0..1</var><var id=\"f\">1..1</var>",
                    "<sum reifiedBy=\"f\"><list>x</list><condition>(eq,1)</condition></sum>"), 2),
                ("fixed false controller", fixture(
                    "<var id=\"x\">0..1</var><var id=\"f\">0..0</var>",
                    "<sum hreifiedTo=\"f\"><list>x</list><condition>(eq,1)</condition></sum>"), 2),
                ("outside interval reification", fixture(
                    "<var id=\"x\">0..1</var><var id=\"y\">0..1</var>" * flag,
                    "<intension reifiedBy=\"f\">ne(x,y)</intension>"), 8),
                ("membership interval", fixture(
                    "<var id=\"x\">0..2</var>" * flag,
                    "<sum reifiedBy=\"f\"><list>x</list><condition>(in,1..2)</condition></sum>"), 6),
                ("non-membership interval", fixture(
                    "<var id=\"x\">0..2</var>" * flag,
                    "<sum hreifiedFrom=\"f\"><list>x</list><condition>(notin,1..1)</condition></sum>"), 6),
                ("empty membership interval", fixture(
                    "<var id=\"x\">0..2</var>" * flag,
                    "<sum reifiedBy=\"f\"><list>x</list><condition>(in,3..3)</condition></sum>"), 6),
                ("full non-membership interval", fixture(
                    "<var id=\"x\">0..2</var>" * flag,
                    "<sum hreifiedTo=\"f\"><list>x</list><condition>(notin,0..2)</condition></sum>"), 6),
                ("literal set with members and gaps", fixture(
                    "<var id=\"x\">0..2</var>" * flag,
                    "<sum reifiedBy=\"f\"><list>x</list><condition>(in,set(1))</condition></sum>"), 6),
                ("literal non-set with members and gaps", fixture(
                    "<var id=\"x\">0..2</var>" * flag,
                    "<sum hreifiedTo=\"f\"><list>x</list><condition>(notin,set(1))</condition></sum>"), 6),
                ("literal set without members", fixture(
                    "<var id=\"x\">0..1</var>" * flag,
                    "<sum hreifiedTo=\"f\"><list>x</list><condition>(in,set(2))</condition></sum>"), 4),
                ("literal set without gaps", fixture(
                    "<var id=\"x\">0..1</var>" * flag,
                    "<sum hreifiedFrom=\"f\"><list>x</list><condition>(notin,set(0,1))</condition></sum>"), 4),
            ]
            for (name, xml, expected) in cases
                @testset "$name" begin
                    check_case(xml, expected)
                end
            end
        end

        @testset "Affine slide templates" begin
            cases = [
                ("instantiation", fixture(binary3,
                    "<slide><list>x y z</list><instantiation><list>%0</list><values>1</values></instantiation></slide>"), 8),
                ("all equal", fixture(binary3,
                    "<slide><list>x y z</list><allEqual><list>%0 %1</list></allEqual></slide>"), 8),
                ("all different", fixture(binary3,
                    "<slide><list>x y z</list><allDifferent><list>%0 %1</list></allDifferent></slide>"), 8),
                ("ordered with lengths", fixture(ternary3,
                    "<slide><list>x y z</list><ordered><list>%0 %1</list><lengths>1</lengths><operator>le</operator></ordered></slide>"), 27),
                ("inline precedence", fixture(binary3,
                    "<slide><list>x y z</list><precedence>%0 %1</precedence></slide>"), 8),
                ("count", fixture(binary3,
                    "<slide><list>x y z</list><count><list>%0 %1</list><values>1</values><condition>(eq,1)</condition></count></slide>"), 8),
                ("nvalues", fixture(binary3,
                    "<slide><list>x y z</list><nValues><list>%0 %1</list><condition>(eq,2)</condition></nValues></slide>"), 8),
                ("cardinality list", fixture(binary3,
                    "<slide><list>x y z</list><cardinality><list>%0 %1</list><values>0 1</values><occurs>1 1</occurs></cardinality></slide>"), 8),
                ("cardinality matrix and fixed variable", fixture(
                    "<var id=\"a\">0..1</var><var id=\"b\">0..1</var><var id=\"c\">0..1</var><var id=\"d\">1..1</var>",
                    "<slide><list collect=\"4\">a b c d</list><cardinality><matrix>(%0,%1)(%2,%3)</matrix><values>0 1</values><rowOccurs>(1,1)(1,1)</rowOccurs><colOccurs>(1,1)(1,1)</colOccurs></cardinality></slide>"), 8),
                ("minimum", fixture(ternary3,
                    "<slide><list>x y z</list><minimum><list>%0 %1</list><condition>(eq,0)</condition></minimum></slide>"), 27),
                ("element value form", fixture(ternary3,
                    "<slide><list>x y z</list><element><list>0 2</list><value>%0</value></element></slide>"), 27),
                ("channel", fixture(binary3,
                    "<slide><list>x y z</list><channel><list>%0 %1</list></channel></slide>"), 8),
                ("reified sum window", fixture(binary3 * flag,
                    "<slide><list>x y z</list><sum reifiedBy=\"f\"><list>%0</list><condition>(ge,1)</condition></sum></slide>"), 16),
                ("circular multiple-list reified window", fixture(binary3 * flag,
                    "<slide circular=\"true\"><list collect=\"2\">x y z</list><list>f</list><intension reifiedBy=\"%2\">lt(%0,%1)</intension></slide>"), 16),
            ]
            for (name, xml, expected) in cases
                @testset "$name" begin
                    check_case(xml, expected)
                end
            end
        end
    end
end
