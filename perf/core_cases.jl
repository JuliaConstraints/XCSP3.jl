"""
    core_cases()

Small satisfiable integer CSPs, one per XCSP3-core constraint family in
sections 4–6, followed by the full-format stretch constraint. Witnesses
use declaration order, starting at x0. Construct fixtures outside timed code.
"""
function core_cases()
    cases = @NamedTuple{family::Symbol, xml::String, values::Vector{Int}}[]
    function add(family, values, body)
        vars = join("<var id=\"x$i\">0..1</var>" for i in 0:(length(values) - 1))
        xml = """<instance format="XCSP3" type="CSP"><variables>$vars</variables><constraints>$body</constraints></instance>"""
        push!(cases, (; family, xml, values))
    end

    pair = "<list>x0 x1</list>"
    triple = "<list>x0 x1 x2</list>"
    transitions = "<transitions>(a,0,b)(b,1,c)</transitions>"
    lists = "<list>x0 x1</list><list>x2 x3</list>"
    matrix = "<matrix>(x0,x1)(x2,x3)</matrix>"
    order = "<operator>lt</operator>"
    tasks = "<origins>x0 x1</origins><lengths>1 1</lengths>"

    add(:intension, [0,1], "<intension>lt(x0,x1)</intension>")
    add(:extension, [0,1], "<extension>$pair<supports>(0,1)(1,0)</supports></extension>")
    add(:regular, [0,1], "<regular>$pair$transitions<start>a</start><final>c</final></regular>")
    add(:mdd, [0,1], "<mdd>$pair$transitions</mdd>")
    add(:all_different, [0,1], "<allDifferent>x0 x1</allDifferent>")
    add(:all_equal, [1,1], "<allEqual>x0 x1</allEqual>")
    add(:ordered, [0,1], "<ordered>$pair$order</ordered>")
    add(:precedence, [0,1], "<precedence>$pair<values>0 1</values></precedence>")
    add(:sum, [0,1], "<sum>$pair<condition>(eq,1)</condition></sum>")
    add(:count, [1,0,1], "<count>$triple<values>1</values><condition>(eq,2)</condition></count>")
    add(:nvalues, [0,1,1], "<nValues>$triple<condition>(eq,2)</condition></nValues>")
    add(:cardinality, [0,1,1], "<cardinality>$triple<values>0 1</values><occurs>1 2</occurs></cardinality>")
    add(:maximum, [0,1], "<maximum>$pair<condition>(eq,1)</condition></maximum>")
    add(:minimum, [0,1], "<minimum>$pair<condition>(eq,0)</condition></minimum>")
    add(:element, [0,1,1], "<element>$pair<index>x2</index><condition>(eq,1)</condition></element>")
    add(:channel, [1,0], "<channel>$pair</channel>")
    add(:no_overlap, [0,1], "<noOverlap>$tasks</noOverlap>")
    add(:cumulative, [0,1], "<cumulative>$tasks<heights>1 1</heights><condition>(le,1)</condition></cumulative>")
    add(:bin_packing, [0,1], "<binPacking>$pair<sizes>1 1</sizes><condition>(le,1)</condition></binPacking>")
    add(:knapsack, [0,1], "<knapsack>$pair<weights>2 1</weights><condition>(le,1)</condition><profits>1 2</profits><condition>(ge,2)</condition></knapsack>")
    add(:circuit, [1,0], "<circuit>x0 x1</circuit>")
    add(:instantiation, [0,1], "<instantiation>$pair<values>0 1</values></instantiation>")
    add(:all_different_lists, [0,1,1,0], "<allDifferent>$lists</allDifferent>")
    add(:lex_lists, [0,1,1,0], "<lex>$lists$order</lex>")
    add(:all_different_matrix, [0,1,1,0], "<allDifferent>$matrix</allDifferent>")
    add(:lex_matrix, [0,1,1,0], "<lex>$matrix$order</lex>")
    add(:element_matrix, [0,1,1,0,0,1], "<element>$matrix<index>x4 x5</index><condition>(eq,1)</condition></element>")
    add(:slide, [0,1,0], "<slide>$triple<intension>ne(%0,%1)</intension></slide>")
    add(:stretch, [0,1,1], "<stretch>$triple<values>0 1</values><widths>1..1 2..2</widths></stretch>")
    return cases
end
