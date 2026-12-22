"""
    scaled_cases()

Satisfiable integer fixtures for the same families and witness order as
`core_cases()`. A size counts entries in the main scope, excluding indices.
Matrices have 2 × 4 or 8 × 8 entries. The extension, automaton and cumulative
pairs hold the witness fixed while varying support count, edges or overlap.
"""
function scaled_cases()
    cases = @NamedTuple{family::Symbol, variant::Symbol, xml::String, values::Vector{Int}}[]
    function add(family, variant, values, body; domain="0..1", indices=Int[])
        vars = join("<var id=\"x$i\">$domain</var>" for i in 0:(length(values) - 1))
        for (i, size) in enumerate(indices)
            vars *= "<var id=\"x$(length(values) + i - 1)\">0..$(size - 1)</var>"
        end
        xml = """<instance format="XCSP3" type="CSP"><variables>$vars</variables><constraints>$body</constraints></instance>"""
        witness = vcat(values, indices .- 1)
        push!(cases, (; family, variant, xml, values=witness))
    end

    names(ids) = join(("x$i" for i in ids), " ")
    row(ids) = "(" * join(("x$i" for i in ids), ",") * ")"
    block(n, start, width) = [Int(mod(i - start, n) < width) for i in 0:(n - 1)]
    order = "<operator>lt</operator>"
    for n in (8, 64)
        variant = Symbol("n", n)
        ids = 0:(n - 1)
        ascending = collect(ids)
        domain = "0..$(n - 1)"
        alternating = [i % 2 for i in ids]
        half = n ÷ 2
        ones_text = join(ones(Int, n), " ")
        list = "<list>$(names(ids))</list>"
        origins = "<origins>$(names(ids))</origins>"
        expression = join(("ne(x$i,x$(i + 1))" for i in 0:2:(n - 2)), ",")
        add(:intension, variant, alternating, "<intension>and($expression)</intension>")

        for dense in (false, true)
            profile = Symbol(variant, dense ? "_dense" : "_sparse")
            # Distinct cyclic runs. The witness is the final support in both tables.
            patterns = dense ? [(start, width) for width in 1:4 for start in ids] :
                [(0, 1), (0, 4)]
            tuples = sort!([block(n, start, width) for (start, width) in patterns])
            supports = join("(" * join(t, ",") * ")" for t in tuples)
            add(:extension, profile, last(tuples),
                "<extension>$list<supports>$supports</supports></extension>")

            # A single accepting path versus a two-state layer for every interior level.
            edges = String[]
            for i in ids
                sources = dense && i > 0 ? (0, 1) : (0,)
                labels = dense ? (0, 1) : (alternating[i + 1],)
                for source in sources, label in labels
                    target = dense && i < n - 1 ? label : 0
                    push!(edges, "(s$(i)_$source,$label,s$(i + 1)_$target)")
                end
            end
            transitions = "<transitions>$(join(edges))</transitions>"
            add(:regular, profile, alternating,
                "<regular>$list$transitions<start>s0_0</start><final>s$(n)_0</final></regular>")
            add(:mdd, profile, alternating, "<mdd>$list$transitions</mdd>")

            duration = dense ? half : 1
            lengths = join(fill(duration, n), " ")
            add(:cumulative, profile, ascending,
                "<cumulative>$origins<lengths>$lengths</lengths><heights>$ones_text</heights><condition>(le,$duration)</condition></cumulative>"; domain)
        end

        add(:all_different, variant, ascending, "<allDifferent>$(names(ids))</allDifferent>"; domain)
        add(:all_equal, variant, ones(Int, n), "<allEqual>$(names(ids))</allEqual>")
        add(:ordered, variant, ascending, "<ordered>$list$order</ordered>"; domain)
        add(:precedence, variant, ascending,
            "<precedence>$list<values>$(join(ascending, " "))</values></precedence>"; domain)
        add(:sum, variant, alternating, "<sum>$list<condition>(eq,$half)</condition></sum>")
        add(:count, variant, alternating,
            "<count>$list<values>1</values><condition>(eq,$half)</condition></count>")
        add(:nvalues, variant, alternating, "<nValues>$list<condition>(eq,2)</condition></nValues>")
        add(:cardinality, variant, alternating,
            "<cardinality>$list<values>0 1</values><occurs>$half $half</occurs></cardinality>")
        add(:maximum, variant, ascending, "<maximum>$list<condition>(eq,$(n-1))</condition></maximum>"; domain)
        add(:minimum, variant, reverse(ascending), "<minimum>$list<condition>(eq,0)</condition></minimum>"; domain)
        add(:element, variant, alternating,
            "<element>$list<index>x$n</index><condition>(eq,1)</condition></element>"; indices=[n])
        add(:channel, variant, reverse(ascending), "<channel>$list</channel>"; domain)
        add(:no_overlap, variant, ascending,
            "<noOverlap>$origins<lengths>$ones_text</lengths></noOverlap>"; domain)
        add(:bin_packing, variant, alternating,
            "<binPacking>$list<sizes>$ones_text</sizes><condition>(le,$half)</condition></binPacking>")
        weights = join(2 .- alternating, " ")
        profits = join(1 .+ alternating, " ")
        add(:knapsack, variant, alternating,
            "<knapsack>$list<weights>$weights</weights><condition>(le,$half)</condition><profits>$profits</profits><condition>(ge,$n)</condition></knapsack>")
        add(:circuit, variant, circshift(ascending, -1), "<circuit>$(names(ids))</circuit>"; domain)
        add(:instantiation, variant, alternating,
            "<instantiation>$list<values>$(join(alternating, " "))</values></instantiation>")

        rows = n == 8 ? 2 : 8
        cols = n ÷ rows
        ranges = [(i * cols):((i + 1) * cols - 1) for i in 0:(rows - 1)]
        lists = join("<list>$(names(r))</list>" for r in ranges)
        matrix = "<matrix>$(join(row.(ranges)))</matrix>"
        latin = [mod(i + j, cols) for i in 0:(rows - 1) for j in 0:(cols - 1)]
        matrix_domain = "0..$(cols - 1)"
        add(:all_different_lists, variant, latin, "<allDifferent>$lists</allDifferent>"; domain=matrix_domain)
        add(:lex_lists, variant, latin, "<lex>$lists$order</lex>"; domain=matrix_domain)
        add(:all_different_matrix, variant, latin, "<allDifferent>$matrix</allDifferent>"; domain=matrix_domain)
        add(:lex_matrix, variant, latin, "<lex>$matrix$order</lex>"; domain=matrix_domain)
        add(:element_matrix, variant, latin,
            "<element>$matrix<index>x$n x$(n+1)</index><condition>(eq,$(last(latin)))</condition></element>";
            domain=matrix_domain, indices=[rows, cols])
        add(:slide, variant, alternating, "<slide>$list<intension>ne(%0,%1)</intension></slide>")
        add(:stretch, variant, [i ÷ 2 % 2 for i in ids],
            "<stretch>$list<values>0 1</values><widths>2..2 2..2</widths></stretch>")
    end
    return cases
end
