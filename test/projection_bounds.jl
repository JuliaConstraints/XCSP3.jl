@testset "Projection bounds on comparison and counting lowerings" begin
    let
        fixture = function (domains, body)
            variables = join("<var id=\"x$(i-1)\">$(domains[i])</var>" for i in eachindex(domains))
            """<instance format="XCSP3" type="CSP"><variables>$variables</variables><constraints>$body</constraints></instance>"""
        end
        check_case = function (name, domains, body, expected)
            xml = fixture(domains, body)
            @testset "$name" begin
                for profile in (:moi_affine, :jump_affine)
                    @test check_projection(parse_instance(xml), profile) == expected
                end
            end
        end

        @testset "Fixed values and infeasible counts" begin
            check_case("fixed first occurrence", ["0", "0..1"],
                "<precedence><list>x0 x1</list><values>0 1</values></precedence>", 2)
            check_case("required last value absent", ["0", "0..1"],
                "<precedence><list>x0 x1</list><values covered='true'>0 1 2</values></precedence>", 2)
            check_case("occurrence outside list width", ["0..1", "0..1", "3"],
                "<cardinality><list>x0 x1</list><values>0</values><occurs>x2</occurs></cardinality>", 4)
            check_case("closed variable value and occurrence", ["0..2", "0..1", "0..1", "0..3"],
                "<cardinality><list>x0 x1</list><values closed='true'>x2</values><occurs>x3</occurs></cardinality>", 48)
        end

        @testset "Symmetric allDifferent restrictions" begin
            check_case("symmetric involution from startIndex zero", fill("0..2", 3),
                "<allDifferent><list restriction=\"symmetric\" startIndex=\"0\">x0 x1 x2</list></allDifferent>", 27)
            check_case("symmetric irreflexive without fixed points", fill("0..2", 3),
                "<allDifferent><list restriction=\"symmetric irreflexive\" startIndex=\"0\">x0 x1 x2</list></allDifferent>", 27)
            check_case("irreflexive with absent and singleton self domains", ["0..2", "0..0", "2..2"],
                "<allDifferent><list restriction=\"symmetric irreflexive\" startIndex=\"0\">x0 x1 x2</list></allDifferent>", 3)
            check_case("symmetric involution with shifted startIndex", fill("1..3", 3),
                "<allDifferent><list restriction=\"symmetric\" startIndex=\"1\">x0 x1 x2</list></allDifferent>", 27)
        end

        @testset "Set collection membership counts" begin
            check_case("distinct sets with a singleton domain member", ["0..1", "1..1", "0..1", "0..1"],
                "<allDifferent><set>x0 x1</set><set>x2 x3</set></allDifferent>", 8)
            check_case("equal sets with a set exception", fill("0..1", 4),
                "<allEqual><set>x0 x1</set><set>x2 x3</set><except>{0}</except></allEqual>", 16)
            check_case("nValues over set collections", fill("0..1", 4),
                "<nValues><set>x0 x1</set><set>x2 x3</set><condition>(eq,1)</condition></nValues>", 16)
        end

        @testset "NValues counting rows and increasing lists" begin
            check_case("increasing list with two distinct values", fill("0..2", 3),
                "<nValues><list restriction=\"increasing\">x0 x1 x2</list><condition>(eq,2)</condition></nValues>", 27)
            check_case("increasing list with excluded value", fill("0..1", 3),
                "<nValues><list restriction=\"increasing\">x0 x1 x2</list><except>0</except><condition>(eq,1)</condition></nValues>", 8)
            check_case("distinct count bounded by a variable target", ["0..1", "0..1", "0..1", "1..2"],
                "<nValues><list>x0 x1 x2</list><condition>(eq,x3)</condition></nValues>", 16)
        end
    end
end

@testset "Lexicographic weights beyond the 32-bit range" begin
    ext = Base.get_extension(XCSP3, :XCSP3MOIExt)
    slots = [("x$i", false) for i in 1:34]
    choices = Dict(name => [MOI.VariableIndex(2i - 1), MOI.VariableIndex(2i)]
        for (i, (name, _)) in enumerate(slots))
    block = ext._xcsp_rank_block(slots, choices)
    @test maximum(t.coefficient for t in block.terms) == 2.0^33
    @test block.score(Dict(name => 2 for (name, _) in slots)) == Int64(2)^34 - 1
end
