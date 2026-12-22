@testset "Discrete boundary regression tests" begin

    @testset "fuzzy_search: irrational root and boolean type errors" begin
        let
            @test_throws ArgumentError XCSP3._fuzzy_integer_root(big(2), big(2))
            @test_throws ArgumentError XCSP3._fuzzy_integer_root(big(5), big(2))
            # Perfect roots still succeed.
            @test XCSP3._fuzzy_integer_root(big(4), big(2)) == big(2)
            @test XCSP3._fuzzy_integer_root(big(8), big(3)) == big(2)
            @test XCSP3._fuzzy_integer_root(big(-8), big(3)) == big(-2)
        end
        let
            @test_throws ArgumentError XCSP3._fuzzy_boolean(XCSP3._RealNumber(1), Dict{String,Int}())
            @test_throws ArgumentError XCSP3._fuzzy_boolean(XCSP3._RealNumber(0), Dict{String,Int}())
            # String names and 0/1 variables are accepted.
            @test XCSP3._fuzzy_boolean("flag", Dict("flag" => 1))
            @test !XCSP3._fuzzy_boolean("flag", Dict("flag" => 0))
        end
    end

    @testset "set_intension: boolean operators in set expressions" begin
        let
            assignment = Dict{String,Any}()
            limit = big(100)
            # :or
            expr_or = parse_expression("or(eq(1,1),eq(1,2))")
            @test XCSP3._eval_set_expression(expr_or, assignment, limit) == true
            expr_or_false = parse_expression("or(eq(1,2),eq(2,3))")
            @test XCSP3._eval_set_expression(expr_or_false, assignment, limit) == false
            # :xor
            expr_xor = parse_expression("xor(eq(1,1),eq(1,2))")
            @test XCSP3._eval_set_expression(expr_xor, assignment, limit) == true
            expr_xor_false = parse_expression("xor(eq(1,1),eq(2,2))")
            @test XCSP3._eval_set_expression(expr_xor_false, assignment, limit) == false
            # :iff
            expr_iff = parse_expression("iff(eq(1,1),eq(2,2))")
            @test XCSP3._eval_set_expression(expr_iff, assignment, limit) == true
            expr_iff_false = parse_expression("iff(eq(1,1),eq(1,2))")
            @test XCSP3._eval_set_expression(expr_iff_false, assignment, limit) == false
            # :imp
            expr_imp = parse_expression("imp(eq(1,2),eq(1,1))")
            @test XCSP3._eval_set_expression(expr_imp, assignment, limit) == true
            expr_imp_false = parse_expression("imp(eq(1,1),eq(1,2))")
            @test XCSP3._eval_set_expression(expr_imp_false, assignment, limit) == false
        end
        let
            expr_not = parse_expression("not(eq(1,2))")
            @test XCSP3._eval_set_expression(expr_not, Dict{String,Any}(), big(100)) == true
            # :and branch
            expr_and = parse_expression("and(eq(1,1),eq(2,2))")
            @test XCSP3._eval_set_expression(expr_and, Dict{String,Any}(), big(100)) == true
        end
    end

    @testset "graph_search: non-graph constraint returns nothing" begin
        let
            constraint = CoreConstraint("c1", :all_different, (; list=["x", "y"]))
            graphs = Dict{String,Any}()
            integers = Dict{String,Any}()
            @test isnothing(XCSP3._graph_relation(constraint, graphs, integers))
        end
        let
            element = XCSP3.CoreElement("allDifferent", Dict{String,String}(), "", XCSP3.CoreElement[])
            constraint = XCSP3.GenericConstraint("c2", "allDifferent", :all_different, element)
            @test isnothing(XCSP3._graph_relation(constraint, Dict{String,Any}(), Dict{String,Any}()))
        end
    end

    @testset "set_search: _set_predicate_scope extras for all relation kinds" begin
        let
            # :partition
            rel_partition = XCSP3._SetRelation(:partition, ["s1", "s2"], "s3")
            scope = XCSP3._set_predicate_scope(rel_partition)
            @test "s3" in scope
            # :set_bool_channel
            rel_bool = XCSP3._SetRelation(:set_bool_channel, ["b1", "b2"], (; first_index=0, set="s1"))
            scope = XCSP3._set_predicate_scope(rel_bool)
            @test "s1" in scope
            # :set_inverse_channel
            rel_inv = XCSP3._SetRelation(:set_inverse_channel, ["s1", "s2"],
                (; first_index=0, second_index=0, right=["t1", "t2"], uses_sets=true))
            scope = XCSP3._set_predicate_scope(rel_inv)
            @test "t1" in scope && "t2" in scope
            # :set_count
            rel_count = XCSP3._SetRelation(:set_count, ["s1"],
                (; targets=["s2"], condition=(; operator=:eq, target="k")))
            scope = XCSP3._set_predicate_scope(rel_count)
            @test "s2" in scope && "k" in scope
            # :set_sum
            rel_sum = XCSP3._SetRelation(:set_sum, ["s1"],
                (; condition=(; operator=:eq, target="k")))
            scope = XCSP3._set_predicate_scope(rel_sum)
            @test "k" in scope
            # :range (in _INDEX_SET_RELATIONS)
            rel_range = XCSP3._SetRelation(:range, ["s1"],
                (; indices="i1", images="s2"))
            scope = XCSP3._set_predicate_scope(rel_range)
            @test "i1" in scope && "s2" in scope
            # :set_element
            rel_elem = XCSP3._SetRelation(:set_element, ["s1", "s2"],
                (; start=0, index="i", target="s3"))
            scope = XCSP3._set_predicate_scope(rel_elem)
            @test "i" in scope && "s3" in scope
            # :all_intersecting
            rel_inter = XCSP3._SetRelation(:all_intersecting, ["s1", "s2"],
                (; operator=:in, target="s3"))
            scope = XCSP3._set_predicate_scope(rel_inter)
            @test "s3" in scope
            # :set_intension (empty extras)
            rel_int = XCSP3._SetRelation(:set_intension, ["s1"], (; value_limit=100))
            scope = XCSP3._set_predicate_scope(rel_int)
            @test scope == ["s1"]
        end
        let
            # Unsupported kind throws.
            rel_bad = XCSP3._SetRelation(:unknown_kind, ["s1"], nothing)
            @test_throws ArgumentError XCSP3._set_predicate_scope(rel_bad)
        end
    end

    @testset "set_search: _set_channel_index boundary" begin
        let
            # Helper used by bool_channel and inverse_channel satisfaction.
            @test XCSP3._set_channel_index(0, 1) == big(0)
            @test XCSP3._set_channel_index(0, 3) == big(2)
            @test XCSP3._set_channel_index(5, 1) == big(5)
            @test XCSP3._set_channel_index(big(10), 2) == big(11)
        end
    end

    @testset "set_search: set element target kind mismatch" begin
        let
            sets = Dict("s"=>(; kind=:set), "t"=>(; kind=:symbolic_set))
            xml = "<element><list>s s</list><index>i</index><value>t</value></element>"
            element = XCSP3._core_element(XCSP3.EzXML.root(XCSP3._parse_xml(xml; huge=true)))
            @test_throws "different set kind" XCSP3._set_connection_relation(:element, element,
                Dict(), sets, Dict("i"=>0:1), Returns(nothing))
        end
    end

    @testset "symbolic_search: counting condition with expression target" begin
        let
            integers = Dict("k" => [0, 1, 2], "m" => [0, 1])
            scope = Set{String}()
            # Target is a plain string (integer variable)
            condition = XCSP3._symbolic_counting_condition!(scope, "(eq,k)", integers)
            @test "k" in scope
            empty!(scope)
            XCSP3._symbolic_counting_condition!(scope, "(in,set(1,5))", integers)
            @test isempty(scope)
            @test_throws ArgumentError XCSP3._symbolic_counting_condition!(scope, "(eq,z)", integers)
            # Set literals cannot contain variables in XCSP3 expressions.
            @test_throws "integer literals" XCSP3._symbolic_counting_condition!(scope, "(in,set(k,5))", integers)
        end
    end

    @testset "symbolic_search: reification controller requires binary domain" begin
        let
            domains = Dict("flag" => [0, 1, 2])  # NOT binary
            @test_throws ArgumentError XCSP3._require_binary_domain(domains, "flag")
            domains_ok = Dict("flag" => [0, 1])
            @test XCSP3._require_binary_domain(domains_ok, "flag") === nothing
        end
    end

    @testset "temporal_search: constraint structure validation" begin
        let
            # Craft an instance with extra text in the constraint element.
            xml = """
            <instance format="XCSP3" type="TCSP">
              <variables>
                <var id="x" type="point"/>
                <var id="y" type="point"/>
              </variables>
              <constraints>
                <dbd id="c1" class="temporal">stray text
                  <scope>x y</scope>
                  <intervals>[0,5]</intervals>
                </dbd>
              </constraints>
            </instance>
            """
            instance = parse_instance(xml)
            @test_throws ArgumentError solve_temporal(instance)
        end
        let
            # Valid temporal constraint passes structure validation.
            xml = """
            <instance format="XCSP3" type="TCSP">
              <variables>
                <var id="x" type="point"/>
                <var id="y" type="point"/>
              </variables>
              <constraints>
                <dbd id="c1">
                  <scope>x y</scope>
                  <intervals>[0,5]</intervals>
                </dbd>
              </constraints>
            </instance>
            """
            instance = parse_instance(xml)
            result = solve_temporal(instance)
            @test verify_temporal_solution(instance, result.assignment)
        end
    end

    @testset "quantified_search: KeyError wrapped as ArgumentError" begin
        let
            # We need a constraint referencing a variable not in the assignment.
            constraint = CoreConstraint("c", :intension,
                (; expression=parse_expression("eq(missing_var,0)"), wrapped=false))
            domains = Dict{String,Any}()
            assignment = Dict{String,Int}()
            @test_throws ArgumentError XCSP3._quantified_holds([constraint], assignment, domains)
        end
    end

    @testset "quantified_search: grammar/regular/mdd scope extraction" begin
        let
            found = Set{String}()
            domains = Dict(k=>0:1 for k in ("x","y","a","b","c"))
            rename = identity
            constraint = CoreConstraint("r", :regular,
                (; list=["x", "y"], transitions=[], start="s", final=["s"]))
            XCSP3._quantified_scope!(found, constraint, domains, rename)
            @test "x" in found && "y" in found
        end
        let
            # :slide with compiled windows
            found = Set{String}()
            domains = Dict(k=>0:1 for k in ("x","y","a","b","c"))
            rename = identity
            constraint = only(parse_core_constraints("<constraints><slide><list>a b c</list><intension>lt(%0,%1)</intension></slide></constraints>"))
            XCSP3._quantified_scope!(found, constraint, domains, rename)
            @test !isempty(found)
        end
    end

    @testset "stochastic_search: symbolic logic transformation" begin
        let
            inner = CoreConstraint("i", :intension,
                (; expression=parse_expression("eq(x,0)"), wrapped=false))
            outer = CoreConstraint("o", :and, (; children=[inner]))
            result = XCSP3._stochastic_symbolic_logic(outer)
            @test result.semantic === :and
            @test hasproperty(result.arguments, :children)
            @test length(result.arguments.children) == 1
        end
        let
            # Intension with logical expression operator gets converted.
            constraint = CoreConstraint("c", :intension,
                (; expression=parse_expression("and(eq(x,0),eq(y,1))"), wrapped=false))
            result = XCSP3._stochastic_symbolic_logic(constraint)
            @test result.semantic === :and
            @test hasproperty(result.arguments, :children)
            @test length(result.arguments.children) == 2
        end
        let
            # imp maps to if_then
            constraint = CoreConstraint("c", :intension,
                (; expression=parse_expression("imp(eq(x,0),eq(y,1))"), wrapped=false))
            result = XCSP3._stochastic_symbolic_logic(constraint)
            @test result.semantic === :if_then
        end
        let
            # Non-logical constraints pass through unchanged.
            constraint = CoreConstraint("c", :all_different, (; list=["x", "y"]))
            result = XCSP3._stochastic_symbolic_logic(constraint)
            @test result === constraint
        end
    end

    @testset "distributed_agents: domain value for finite and unbounded domains" begin
        let
            domain = XCSP3.Domain([0, 1, 2])
            value = XCSP3._distributed_domain_value(domain)
            @test value in domain
        end
        let
            domain = XCSP3._UnboundedSolutionDomain([(nothing, big(5))])
            value = XCSP3._distributed_domain_value(domain)
            @test value isa Integer
        end
    end

    @testset "set_search: lower_set_objective rejects non-expression objectives using sets" begin
        let
            xml = """
            <instance format="XCSP3" type="COP">
              <variables>
                <var id="s" type="set"><possible>0 1 2</possible></var>
              </variables>
              <constraints/>
              <objectives>
                <minimize type="sum"><list>s</list></minimize>
              </objectives>
            </instance>
            """
            instance = parse_instance(xml)
            @test_throws "set objectives require" solve_set(instance)
        end
    end

    @testset "RCC8 disjunctive relation witness" begin
        let
            xml = """
            <instance format="XCSP3" type="QSTR">
              <variables>
                <var id="a" type="region"/>
                <var id="b" type="region"/>
                <var id="c" type="region"/>
              </variables>
              <constraints>
                <region type="rcc8" id="r1"><scope>a b</scope><relation>dc ec</relation></region>
                <region type="rcc8" id="r2"><scope>b c</scope><relation>dc ec</relation></region>
                <region type="rcc8" id="r3"><scope>a c</scope><relation>dc eq</relation></region>
              </constraints>
            </instance>
            """
            instance = parse_instance(xml)
            result = solve_rcc8(instance)
            @test result.visited >= 2
            @test verify_rcc8_solution(instance, result.assignment)
        end
    end
end

@testset "Undirected cycle degrees and generated graph names" begin
    function graph(edges; objective="")
        kind = isempty(objective) ? "CSP" : "COP"
        parse_instance("""
            <instance format="XCSP3" type="$kind">
              <variables><var id="xcspGraphMember" type="undirected graph">
                <required><nodes>a b c</nodes><edges>$edges</edges></required>
                <possible><nodes/><edges/></possible>
              </var></variables>
              <constraints><nCircuits><graph>xcspGraphMember</graph>
                <condition>(eq,1)</condition></nCircuits></constraints>
              $objective
            </instance>
            """)
    end
    cycle = graph("(a,b)(b,c)(a,c)")
    @test verify_graph_solution(cycle, solve_graph(cycle; time_limit_sec=60).assignment)
    @test solve_graph(graph("(a,b)(b,c)"); time_limit_sec=60).infeasibility_proven
    objective = "<objectives><minimize>xcspGraphMember</minimize></objectives>"
    @test_throws "requires integer objectives" solve_graph(graph("(a,b)"; objective))
end

@testset "Reified symbolic violation cost" begin
    instance = parse_instance("""<instance format="XCSP3" type="CSP"><variables>
        <var id="color" type="symbolic">red blue</var><var id="c">0..3</var><var id="flag">0..1</var>
        </variables><constraints><extension type="soft" violationCost="3" reifiedBy="flag">
        <list>color</list><supports>red</supports><cost>c</cost></extension></constraints></instance>""")
    for color in ("red", "blue"), c in 0:3, flag in 0:1
        assignment = Dict("color"=>color, "c"=>c, "flag"=>flag)
        @test verify_symbolic_solution(instance, assignment) == ((flag == 1) == (c == (color == "red" ? 0 : 3)))
    end
end

@testset "Implicit communication follows the scope graph" begin
    xml = """<instance format="XCSP3" type="DisCSP">
        <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
        <constraints><intension id="both">ne(x,y)</intension></constraints>
        <agents ctrsModel="TKC" commModel="scope">
            <agent id="a"><vars>x</vars></agent><agent id="b"><vars>y</vars></agent>
        </agents></instance>"""
    topology(source) = XCSP3._distributed_agents(parse_instance(source), ["x","y"], [["x","y"]], Dict())
    @test getfield.(topology(xml), :links) == [Dict(2=>0), Dict(1=>0)]
    @test_throws "requires <comm>" topology(replace(xml, "commModel=\"scope\""=>""))
end

@testset "Unit membership proves fuzzy optimality" begin
    model = parse_instance("""<instance format="XCSP3" type="FCSP">
        <variables><var id="x">0..1</var></variables>
        <constraints><intension type="fuzzy">x</intension></constraints></instance>""")
    report = FuzzySolution(:optimum, ["x"], [1]; degree=1)
    @test verify_solution(model, report; optimality_budget=1).optimality === :proven
end

@testset "Symbolic distinct counts without exclusions" begin
    model = parse_instance("""<instance format="XCSP3" type="CSP">
        <variables><var id="a" type="symbolic">red blue</var><var id="b" type="symbolic">red blue</var></variables>
        <constraints><nValues><list>a b</list><condition>(eq,2)</condition></nValues></constraints></instance>""")
    for a in ("red","blue"), b in ("red","blue")
        @test verify_symbolic_solution(model, Dict("a"=>a, "b"=>b)) == (a != b)
    end
end

@testset "Programmatic predicates with symbolic observations" begin
    source = parse_instance("""<instance format="XCSP3" type="SCSP">
        <variables><var id="coin" type="symbolic stochastic">heads:1/2 tails:1/2</var>
        <var id="b">0..1</var></variables>
        <constraints threshold="1"><intension>eq(b,1)</intension></constraints>
        <stages><stochastic>coin</stochastic><decision>b</decision></stages>
        </instance>""")
    model = Instance(; type=source.type, variables=source.variables,
        constraints=XCSP3.AbstractConstraint[XCSP3.IntensionConstraint(nothing,"eq(b,1)")],
        annotations=source.annotations)
    plan = XCSP3._prepare_stochastic(source, 10)
    choices = merge(plan.search_choices, Dict("b"=>XCSP3.Domain()))
    @test isempty(XCSP3._search_stochastic(merge(plan, (;search_choices=choices)), Returns(nothing)))
    @test solve_stochastic(model; time_limit_sec=60).policy.probabilities == [1]
    @test isnothing(XCSP3._set_relation(only(model.constraints), Dict(), Dict(), Dict(), Returns(nothing), 100))
end

@testset "Integer violation costs in a mixed symbolic model" begin
    model = parse_instance("""<instance format="XCSP3" type="CSP">
        <variables><var id="s" type="symbolic">red blue</var><var id="b">0..1</var><var id="c">0..1</var></variables>
        <constraints><intension type="soft" violationCost="1">eq(b,1)<cost>c</cost></intension>
        <extension><list>s</list><supports>red</supports></extension></constraints></instance>""")
    # A cost variable does not determine whether the body uses a symbol.
    symbols = Dict("s"=>["red", "blue"])
    @test !XCSP3._symbolic_scope(first(model.constraints), Dict(), symbols)
    soft_table = only(parse_core_constraints("""<constraints>
        <extension type="soft" violationCost="1"><list>s</list><supports>red</supports><cost>c</cost></extension>
        </constraints>"""))
    @test XCSP3._symbolic_scope(soft_table, Dict(), symbols)
    result = solve_symbolic(model; time_limit_sec=60)
    @test result.status === :feasible
    @test verify_symbolic_solution(model, result.assignment)
    @test !verify_symbolic_solution(model, Dict("s"=>"red", "b"=>1))
    for b in 0:1, c in 0:1
        @test verify_symbolic_solution(model, Dict("s"=>"red", "b"=>b, "c"=>c)) == (b+c == 1)
    end
end

@testset "Compact symbolic equality" begin
    element = XCSP3.CoreElement("allEqual", Dict{String,String}(), "a b", XCSP3.CoreElement[])
    domains = Dict(name => ["red", "blue"] for name in ("a", "b"))
    predicate = XCSP3._symbolic_body(:all_equal, element, Dict(), domains, Dict(); max_grammar_work=100)
    @test predicate.accepts(Dict("a"=>"red", "b"=>"red"))
    @test !predicate.accepts(Dict("a"=>"red", "b"=>"blue"))
end
