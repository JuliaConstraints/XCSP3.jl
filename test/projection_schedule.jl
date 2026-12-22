@testset "Projection scheduling and connection edge cases" begin
    function projection_xml(variables, constraint)
        declared = join("<var id=\"$(name)\">$(domain)</var>" for (name, domain) in variables)
        return "<instance format=\"XCSP3\" type=\"CSP\"><variables>$declared</variables><constraints>$constraint</constraints></instance>"
    end

    function projection_case(variables, constraint)
        xml = projection_xml(variables, constraint)
        for profile in (:moi_affine, :jump_affine)
            @test check_projection(parse_instance(xml), profile) > 0
        end
    end

    @testset "connection extremum views" begin
        projection_case([("x0", "0..0"), ("x1", "0..1")],
            "<maximum><list>x0 x1</list><condition>(eq,1)</condition></maximum>")
        projection_case([("x0", "0..1")],
            "<minimum><list>x0 2</list><condition>(eq,0)</condition></minimum>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<maximum><list>sub(1,x0) x1</list><condition>(eq,0)</condition></maximum>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<maximum><list>x0 x1</list><condition>(notin,set(0))</condition></maximum>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..1")],
            "<maximum><list>x0 x1</list><condition>(eq,x2)</condition></maximum>")
    end

    @testset "connection arg extrema ranks" begin
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..1")],
            "<maximumArg><list>x0 x1 x2</list><condition>(in,0..1)</condition></maximumArg>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..1"), ("i", "0..2")],
            "<maximumArg rank=\"first\"><list>x0 x1 x2</list><condition>(eq,i)</condition></maximumArg>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("i", "1..2")],
            "<minimumArg rank=\"last\"><list startIndex=\"1\">x0 x1</list><condition>(eq,i)</condition></minimumArg>")
    end

    @testset "connection element and channel" begin
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("i", "0..2"), ("v", "0..1")],
            "<element><list startIndex=\"1\">x0 x1</list><index>i</index><condition>(eq,v)</condition></element>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("i", "0..1")],
            "<element><list>x0 x1</list><index>i</index><condition>(notin,0..0)</condition></element>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..2")],
            "<channel><list startIndex=\"1\">x0 x1</list><value>x2</value></channel>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..1"), ("x3", "0..0")],
            "<channel><list>x0 x1</list><list>x2 x3</list></channel>")
    end

    @testset "scheduling sum views and conditions" begin
        projection_case([("x0", "0..1")],
            "<sum><list>x0 1</list><condition>(eq,2)</condition></sum>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..2")],
            "<sum><list>x0 x1</list><condition>(eq,x2)</condition></sum>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<sum><list>x0 x1</list><condition>(notin,set(0))</condition></sum>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<sum><list>x0 x1</list><condition>(in,3..4)</condition></sum>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<sum><list>x0 x1</list><condition>(notin,0..0)</condition></sum>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..1")],
            "<sum><list>x0 x2</list><coeffs>mul(x1,2) 1</coeffs><condition>(eq,3)</condition></sum>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..1"), ("x3", "0..1")],
            "<sum><list>add(x0,x1) sub(x2,x3)</list><condition>(eq,1)</condition></sum>")
        projection_case([("x0", "0..1")],
            "<sum><list>add(x0,1) 2</list><condition>(eq,4)</condition></sum>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..3")],
            "<sum><list>add(x0,1) x1</list><condition>(eq,x2)</condition></sum>")
    end

    @testset "scheduling packing" begin
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<knapsack><list>x0 x1</list><weights>1 1</weights><condition>(notin,0..0)</condition><profits>1 1</profits><condition>(ge,1)</condition></knapsack>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<knapsack><list>x0 x1</list><weights>1 1</weights><condition>(in,set(1,2))</condition><profits>1 1</profits><condition>(ge,1)</condition></knapsack>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<binPacking><list>x0 x1</list><sizes>1 1</sizes><condition>(ge,3)</condition></binPacking>")
        projection_case([("x0", "0..2"), ("x1", "0..2")],
            "<binPacking><list>x0 x1</list><sizes>1 1</sizes><conditions startIndex=\"1\">(le,1) (le,2)</conditions></binPacking>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<binPacking><list>x0 x1</list><sizes>1 1</sizes><condition>(in,set(2))</condition></binPacking>")
    end

    @testset "scheduling cumulative" begin
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("d0", "0..1"), ("d1", "0..1")],
            "<cumulative><origins>x0 x1</origins><lengths>d0 d1</lengths><heights>1 1</heights><condition>(le,1)</condition></cumulative>")
        projection_case([("x0", "0..0"), ("x1", "0..1")],
            "<cumulative><origins>x0 x1</origins><lengths>1 1</lengths><heights>1 1</heights><condition>(le,1)</condition></cumulative>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("x2", "0..2")],
            "<cumulative><origins>x0 x1</origins><lengths>1 1</lengths><heights>1 1</heights><condition>(le,x2)</condition></cumulative>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("m0", "0..2"), ("m1", "0..2")],
            "<cumulative><origins>x0 x1</origins><lengths>1 1</lengths><heights>1 1</heights><machines>m0 m1</machines><conditions>(le,1) (le,1)</conditions></cumulative>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("e0", "1..1"), ("e1", "1..2")],
            "<cumulative><origins>x0 x1</origins><lengths>1 1</lengths><ends>e0 e1</ends><heights>1 1</heights><condition>(le,1)</condition></cumulative>")
        projection_case([("x0", "0..1"), ("x1", "0..1"), ("h0", "0..1"), ("h1", "0..1")],
            "<cumulative><origins>x0 x1</origins><lengths>1 1</lengths><heights>h0 h1</heights><condition>(le,1)</condition></cumulative>")
    end

    @testset "scheduling noOverlap" begin
        projection_case([("x0", "0..1"), ("y0", "0..1"), ("x1", "0..1"), ("y1", "0..1"), ("w", "-1..1")],
            "<noOverlap><origins>(x0,y0)(x1,y1)</origins><lengths>(w,1)(1,1)</lengths></noOverlap>")
        projection_case([("x0", "0..1"), ("x1", "0..1")],
            "<noOverlap><origins>x0 x1</origins><lengths>0 1</lengths></noOverlap>")
        projection_case([("x0", "0..1"), ("x1", "2..3")],
            "<noOverlap><origins>x0 x1</origins><lengths>1 1</lengths></noOverlap>")
        projection_case([("x0", "0..0"), ("x1", "0..1")],
            "<noOverlap><origins>x0 x1</origins><lengths>1 1</lengths></noOverlap>")
    end
end
