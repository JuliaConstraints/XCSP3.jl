"""
    variant_cases()

Integer CSP fixtures for individual syntax and semantic variants. Each XML
document has one constraint and a complete feasible witness. The source XML
retains compact and legacy spellings even when a writer normalizes them.
Proof-only refutations require unsatisfiable inputs and are excluded.
"""
function variant_cases()
    cases = @NamedTuple{family::Symbol, variant::Symbol, xml::String, assignment::Dict{String,Int}}[]
    function add(family, variant, body, values; domains = fill("0..1", length(values)))
        @assert length(values) == length(domains)
        vars = join("<var id=\"x$(i-1)\">$(domains[i])</var>" for i in eachindex(values))
        xml = """<instance format="XCSP3" type="CSP"><variables>$vars</variables><constraints>$body</constraints></instance>"""
        assignment = Dict("x$(i-1)" => v for (i, v) in enumerate(values))
        push!(cases, (; family, variant, xml, assignment))
    end

    pair = "<list>x0 x1</list>"
    triple = "<list>x0 x1 x2</list>"
    lists = "<list>x0 x1</list><list>x2 x3</list>"
    matrix = "<matrix>(x0,x1)(x2,x3)</matrix>"
    one = "<condition>(eq,1)</condition>"
    wide = ["0..4", "1..3"]

    for (variant, expression, values) in (
        (:bounded_integer_exponent, "eq(pow(x0,x1),8)", [2,3]),
        (:integer_inline, "lt(x0,x1)", [1,2]),
        (:integer_nonlinear_products, "eq(mul(x0,x1),6)", [2,3]),
        (:integer_wrapped, "<function>lt(x0,x1)</function>", [1,2]),
        (:nonzero_variable_integer_divisor, "eq(div(x0,x1),2)", [4,2]),
        (:piecewise_linear_integer, "eq(abs(sub(x0,x1)),2)", [0,2]),
    )
        add(:intension, variant, "<intension>$expression</intension>", values; domains = wide)
    end

    for (variant, content) in (
        (:covered, """$triple<values covered="true">0 1</values>"""),
        (:explicit, "$triple<values>0 1</values>"),
        (:implicit, triple),
        (:inline_implicit, "x0 x1 x2"),
    )
        add(:precedence, variant, "<precedence>$content</precedence>", [0,1,0])
    end

    for (variant, content, values) in (
        (:coefficient_views, "$pair<coeffs>abs(x2) sub(x3,1)</coeffs>$one", [1,1,1,1]),
        (:integer_coefficients, "$pair<coeffs>2 -1</coeffs>$one", [1,1]),
        (:interval_condition, "$pair<condition>(in,1..2)</condition>", [0,1]),
        (:repeated_coefficients, "$pair<coeffs>2x2</coeffs><condition>(eq,2)</condition>", [0,1]),
        (:scope_views, "<list>add(x0,1) abs(x1)</list>$one", [0,0]),
        (:unit_coefficients, "$pair$one", [0,1]),
        (:variable_coefficients, "$pair<coeffs>x2 x3</coeffs>$one", [1,1,1,0]),
    )
        add(:sum, variant, "<sum>$content</sum>", values)
    end

    for (family, target) in ((:maximum, 1), (:minimum, 0))
        for (variant, scope) in ((:integer_list, pair), (:integer_views, "<list>abs(x0) sub(x1,1)</list>"))
            add(family, variant, "<$family>$scope<condition>(eq,$target)</condition></$family>",
                variant === :integer_list ? [0,1] : [1,1])
        end
    end

    add(:element, :indexed_values, "<element><list>0 1</list><index>x0</index>$one</element>", [1])
    add(:element, :indexed_variables, "<element>$pair<index>x2</index>$one</element>", [0,1,1])
    add(:element, :legacy_value, "<element>$pair<index>x2</index><value>1</value></element>", [0,1,1])
    add(:element, :member, "<element>$pair<value>x2</value></element>", [1,0,1])

    add(:channel, :boolean_selection, "<channel>$pair<value>x2</value></channel>", [0,1,1])
    add(:channel, :equal_inverse, "<channel>$lists</channel>", [1,0,1,0])
    add(:channel, :inline_involution, "<channel>x0 x1</channel>", [1,0])
    add(:channel, :involution, "<channel>$pair</channel>", [1,0])
    add(:channel, :partial_inverse, "<channel>$pair<list>x2 x3 x4</list></channel>",
        [2,0,1,0,0]; domains = ["0..2","0..2","0..1","0..1","0..1"])

    for (variant, origins, widths, values) in (
        (:integer_boxes, "(x0,x1)(x2,x3)", "(1,1)(1,1)", [0,0,1,0]),
        (:integer_tasks, "x0 x1", "1 1", [0,1]),
        (:mixed_integer_box_widths, "(x0,x1)(x2,x3)", "(x4,1)(1,x5)", [0,0,1,0,1,1]),
        (:mixed_integer_task_widths, "x0 x1", "x2 1", [0,1,1]),
        (:zero_not_ignored, "x0 x1", "0 1", [0,1]),
    )
        flag = variant === :zero_not_ignored ? " zeroIgnored=\"false\"" : ""
        body = "<noOverlap$flag><origins>$origins</origins><lengths>$widths</lengths></noOverlap>"
        add(:no_overlap, variant, body, values)
    end
    add(:cumulative, :integer_tasks,
        "<cumulative><origins>x0 x1</origins><lengths>1 1</lengths><heights>1 1</heights><condition>(le,1)</condition></cumulative>", [0,1])

    for (variant, condition, values) in (
        (:limits, "<limits>1 1</limits>", [0,1]),
        (:loads, "<loads>x2 x3</loads>", [0,1,1,1]),
        (:uniform_condition, "<condition>(le,1)</condition>", [0,1]),
    )
        add(:bin_packing, variant, "<binPacking>$pair<sizes>1 1</sizes>$condition</binPacking>", values)
    end
    add(:knapsack, :integer_quantities,
        "<knapsack>$pair<weights>2 1</weights><condition>(le,5)</condition><profits>3 2</profits><condition>(ge,8)</condition></knapsack>",
        [2,1]; domains = ["0..3","0..3"])
    add(:instantiation, :compact_integer_values,
        "<instantiation>$triple<values>1x2 0</values></instantiation>", [1,1,0])
    add(:instantiation, :integer, "<instantiation>$pair<values>0 1</values></instantiation>", [0,1])

    add(:all_different_lists, :integer_tuples, "<allDifferent>$lists</allDifferent>", [0,1,1,0])
    add(:lex_lists, :integer_tuples, "<lex>$lists<operator>lt</operator></lex>", [0,1,1,0])
    add(:all_different_matrix, :integer_matrix, "<allDifferent>$matrix</allDifferent>", [0,1,1,0])
    add(:element, :integer_matrix,
        "<element>$matrix<index>x4 x5</index>$one</element>", [0,1,1,0,0,1])
    add(:element, :integer_matrix_values,
        "<element><matrix>(0,1)(1,0)</matrix><index>x0 x1</index>$one</element>", [0,1])
    add(:element, :legacy_matrix_value,
        "<element>$matrix<index>x4 x5</index><value>1</value></element>", [0,1,1,0,0,1])

    different = "<intension>ne(%0,%1)</intension>"
    add(:slide, :circular,
        """<slide circular="true"><list>x0 x1 x2 x3</list>$different</slide>""", [0,1,0,1])
    add(:slide, :integer_extension,
        "<slide>$triple<extension><list>%0 %1</list><supports>(0,1)(1,0)</supports></extension></slide>", [0,1,0])
    add(:slide, :integer_intension, "<slide>$triple$different</slide>", [0,1,0])
    add(:slide, :linear_offset,
        """<slide><list offset="2">x0 x1 x2 x3</list>$different</slide>""", [0,1,1,0])

    for (variant, scope, tag, tuples, values) in (
        (:ordinary_negative, pair, "conflicts", "(0,0)(1,1)", [0,1]),
        (:ordinary_positive, pair, "supports", "(0,1)(1,0)", [1,0]),
        (:short_negative, triple, "conflicts", "(0,*,0)(1,1,*)", [1,0,1]),
        (:short_positive, triple, "supports", "(1,*,0)(0,1,*)", [0,1,1]),
        (:unary_negative, "<list>x0</list>", "conflicts", "0", [1]),
        (:unary_positive, "<list>x0</list>", "supports", "0", [0]),
    )
        add(:extension, variant, "<extension>$scope<$tag>$tuples</$tag></extension>", values)
    end

    for (variant, edges) in (
        (:deterministic, "(s,0,s)(s,1,t)(t,0,s)(t,1,t)"),
        (:nondeterministic, "(s,0,s)(s,0,a)(a,1,t)"),
    )
        add(:regular, variant,
            "<regular>$triple<transitions>$edges</transitions><start>s</start><final>t</final></regular>",
            [0,0,1])
    end
    add(:mdd, :layered_integer,
        "<mdd>$pair<transitions>(s,0,a)(s,1,b)(a,1,t)(b,0,t)</transitions></mdd>", [1,0])

    add(:all_different, :integer_except, "<allDifferent>$triple<except>0</except></allDifferent>", [0,0,1])
    add(:all_different, :integer_list, "<allDifferent>x0 x1</allDifferent>", [1,0])
    add(:all_different, :integer_views, "<allDifferent>add(x0,1) x1</allDifferent>", [1,1])
    add(:all_equal, :integer_except, "<allEqual>$triple<except>0</except></allEqual>", [1,0,1])
    add(:all_equal, :integer_list, "<allEqual>x0 x1</allEqual>", [1,1])
    add(:all_equal, :integer_views, "<allEqual>add(x0,1) x1</allEqual>", [0,1])
    add(:ordered, :integer_list, "<ordered>$pair<operator>lt</operator></ordered>", [0,1])
    add(:ordered, :integer_lengths,
        "<ordered>$triple<lengths>1 2</lengths><operator>le</operator></ordered>",
        [0,1,3]; domains = fill("0..3", 3))
    add(:ordered, :variable_lengths,
        "<ordered>$triple<lengths>x3 x4</lengths><operator>le</operator></ordered>",
        [0,2,3,2,1]; domains = fill("0..3", 5))

    add(:count, :constant_values, "<count>$triple<values>1</values>$one</count>", [0,0,1])
    add(:count, :integer_views, "<count><list>add(x0,1) x1</list><values>1</values>$one</count>", [0,0])
    add(:count, :variable_values, "<count>$triple<values>x3</values>$one</count>", [0,1,1,0])
    add(:nvalues, :integer_except, "<nValues>$triple<except>0</except>$one</nValues>", [1,0,1])
    add(:nvalues, :integer_list, "<nValues>$triple<condition>(eq,2)</condition></nValues>", [0,1,1])
    add(:nvalues, :integer_views, "<nValues><list>add(x0,1) x1</list>$one</nValues>", [0,1])
    for (variant, targets, occurs, values) in (
        (:closed, """<values closed="true">0 1</values>""", "1 2", [0,1,1]),
        (:open, "<values>1</values>", "1", [0,1,0]),
        (:interval_occurrences, "<values>0 1</values>", "1..2 1..2", [0,0,1]),
        (:variable_occurrences, "<values>0</values>", "x3", [0,1,1,1]),
        (:distribute, "<values>x3 x4</values>", "x5 x6", [0,1,1,1,0,2,1]),
    )
        domains = fill("0..1", length(values))
        variant === :distribute && (domains[6:7] .= "0..3")
        add(:cardinality, variant, "<cardinality>$triple$targets<occurs>$occurs</occurs></cardinality>",
            values; domains)
    end

    add(:circuit, :inline_list, "<circuit>x0 x1</circuit>", [1,0])
    for (variant, start, size) in (
        (:list, 0, ""),
        (:constant_size, 0, "2"),
        (:variable_size, 0, "x3"),
        (:shifted_list, 1, ""),
        (:shifted_constant_size, 1, "2"),
        (:shifted_variable_size, 1, "x3"),
    )
        scope = iszero(start) ? triple : """<list startIndex="1">x0 x1 x2</list>"""
        size_tag = isempty(size) ? "" : "<size>$size</size>"
        # The third vertex is a fixed point when the circuit has size two.
        values = start .+ (isempty(size) ? [1,2,0] : [1,0,2])
        domains = fill("$start..$(start + 2)", 3)
        if size == "x3"
            push!(values, 2)
            push!(domains, "1..3")
        end
        add(:circuit, variant, "<circuit>$scope$size_tag</circuit>", values; domains)
    end
    add(:instantiation, :posted_integer_solution,
        """<instantiation type="solution">$pair<values>1 *</values></instantiation>""", [1,0])
    add(:lex_matrix, :integer_matrix, "<lex>$matrix<operator>lt</operator></lex>", [0,1,1,0])
    return cases
end
