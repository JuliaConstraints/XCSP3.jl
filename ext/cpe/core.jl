function _cpe_cardinality_block!(binder, values, occurrences::Bool)
    references = map(value -> _cpe_reference(binder, value), values)
    if all(name -> name !== nothing, references)
        for name in references
            push!(binder.scope, binder.variables[name])
        end
        return CPE.XCSP3Variables(length(values))
    end
    any(name -> name !== nothing, references) &&
        throw(ArgumentError("cardinality blocks cannot mix constants and variables"))
    if occurrences
        converted = map(values) do value
            value isa Tuple{<:Integer,<:Integer} ? (first(value):last(value)) : value
        end
        return CPE.XCSP3Constants(converted)
    end
    return CPE.XCSP3Constants(values)
end

function _cpe_cardinality!(binder, arguments)
    isnothing(binder.scope) &&
        throw(ArgumentError("a cardinality template requires a concrete MOI scope"))
    references = map(value -> _cpe_reference(binder, value), arguments.list)
    all(name -> name !== nothing, references) ||
        throw(ArgumentError("XCSP3Cardinality requires a direct variable list"))
    for name in references
        push!(binder.scope, binder.variables[name])
    end
    values = _cpe_cardinality_block!(binder, arguments.values, false)
    occurs = _cpe_cardinality_block!(binder, arguments.occurs, true)
    return CPE.XCSP3Cardinality(length(arguments.list);
        values, occurs, closed=get(arguments, :closed, false))
end

function _cpe_comparison_arguments!(binder, arguments)
    if hasproperty(arguments, :expressions)
        return (list=_cpe_list!(binder, arguments.expressions), lists=nothing, matrix=nothing)
    elseif hasproperty(arguments, :lists) && !isnothing(arguments.lists)
        lists = Tuple(_cpe_list!(binder, list) for list in arguments.lists)
        return (list=nothing, lists, matrix=nothing)
    elseif hasproperty(arguments, :matrix) && !isnothing(arguments.matrix)
        return (list=nothing, lists=nothing, matrix=_cpe_matrix!(binder, arguments.matrix))
    end
    return (list=_cpe_list!(binder, arguments.list), lists=nothing, matrix=nothing)
end

function _cpe_element_arguments!(binder, arguments)
    matrix = arguments.matrix
    entries = matrix ? _cpe_matrix!(binder, arguments.entries) :
                      _cpe_list!(binder, arguments.entries)
    indexed = !isempty(arguments.indices)
    index = !matrix && indexed ? _cpe_argument!(binder, only(arguments.indices)) : nothing
    row_index = matrix ? _cpe_argument!(binder, arguments.indices[1]) : nothing
    column_index = matrix ? _cpe_argument!(binder, arguments.indices[2]) : nothing
    member = !matrix && !indexed && arguments.value_form
    value = member ? _cpe_argument!(binder, arguments.condition.target) : nothing
    condition = member ? nothing : _cpe_condition!(binder, arguments.condition)
    return _cpe_args(
        :list => matrix ? nothing : entries,
        :matrix => matrix ? entries : nothing,
        :index => index,
        :row_index => row_index,
        :column_index => column_index,
        :rank => get(arguments, :rank, nothing),
        :start_index => !matrix && indexed ? first(arguments.starts) : nothing,
        :row_start => matrix ? first(arguments.starts) : nothing,
        :column_start => matrix ? last(arguments.starts) : nothing,
        :condition => condition,
        :value => value,
    )
end

function _cpe_slide_arguments!(binder, arguments)
    lists = Tuple(_cpe_list!(binder, list) for list in arguments.lists)
    fixed = hasproperty(arguments, :fixed) ? _cpe_list!(binder, arguments.fixed) : nothing
    template_variables = Dict{String,Nothing}(name => nothing for name in arguments.parameters)
    template_binder = (variables=template_variables, positions=Dict{String,Int}(), scope=nothing)
    for name in arguments.parameters
        _cpe_position_index!(template_binder, name)
    end
    template = _cpe_build_set!(template_binder, arguments.compiled)
    return _cpe_args(
        :lists => lists,
        :offsets => arguments.offsets,
        :collects => arguments.collects,
        :circular => get(arguments, :circular, false),
        :fixed => fixed,
        :template => template,
    )
end

function _cpe_core_arguments!(binder, constraint)
    family = constraint.semantic
    arguments = constraint.arguments
    if family === :intension
        return _cpe_args(:expression => _cpe_argument!(binder, arguments.expression))
    elseif family === :precedence
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :values => arguments.values,
            :covered => get(arguments, :covered, false),
        )
    elseif family === :sum
        coefficients = isnothing(arguments.coeffs) ? nothing : _cpe_list!(binder, arguments.coeffs)
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :coefficients => coefficients,
            :condition => _cpe_condition!(binder, arguments.condition),
        )
    elseif family in (:minimum, :maximum)
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :index => hasproperty(arguments, :index) ? _cpe_argument!(binder, arguments.index) : nothing,
            :rank => get(arguments, :rank, nothing),
            :start_index => get(arguments, :start_index, nothing),
            :condition => _cpe_condition!(binder, arguments.condition),
        )
    elseif family === :element
        return _cpe_element_arguments!(binder, arguments)
    elseif family === :channel
        second = isnothing(arguments.other) ? nothing : _cpe_list!(binder, arguments.other)
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :second => second,
            :value => isnothing(arguments.value) ? nothing : _cpe_argument!(binder, arguments.value),
            :start_index => get(arguments, :first_index, 0),
            :second_start => isnothing(arguments.other) ? nothing : get(arguments, :other_index, 0),
        )
    elseif family === :no_overlap
        boxed = first(arguments.origins) isa Union{Tuple,AbstractVector}
        origins = boxed ? _cpe_matrix!(binder, arguments.origins; schedule=true) :
                          _cpe_list!(binder, arguments.origins)
        lengths = boxed ? _cpe_matrix!(binder, arguments.lengths; schedule=true) :
                          _cpe_list!(binder, arguments.lengths)
        return _cpe_args(
            :origins => origins,
            :lengths => lengths,
            :dim => boxed ? length(first(arguments.origins)) : 1,
            :zero_ignored => get(arguments, :zero_ignored, true),
        )
    elseif family === :cumulative
        return _cpe_args(
            :origins => _cpe_list!(binder, arguments.origins),
            :lengths => _cpe_list!(binder, arguments.lengths),
            :heights => _cpe_list!(binder, arguments.heights),
            :condition => _cpe_condition!(binder, arguments.condition),
        )
    elseif family === :bin_packing
        list = _cpe_list!(binder, arguments.list)
        sizes = _cpe_list!(binder, arguments.sizes)
        condition = loads = conditions = nothing
        if arguments.mode === :condition
            condition = _cpe_condition!(binder, only(arguments.conditions))
        elseif arguments.mode === :limits
            conditions = map(condition -> _cpe_condition!(binder, condition), arguments.conditions)
        elseif arguments.mode === :loads
            loads = map(condition -> _cpe_argument!(binder, condition.target), arguments.conditions)
        else
            throw(ArgumentError("unsupported binPacking mode $(arguments.mode)"))
        end
        return _cpe_args(
            :list => list,
            :sizes => sizes,
            :condition => condition,
            :conditions => conditions,
            :loads => loads,
            :start_index => get(arguments, :start_index, 0),
            :occupied_only => get(arguments, :occupied_only, nothing),
        )
    elseif family === :knapsack
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :weights => _cpe_list!(binder, arguments.weights),
            :profits => _cpe_list!(binder, arguments.profits),
            :weight_condition => _cpe_condition!(binder, arguments.weight_condition),
            :profit_condition => _cpe_condition!(binder, arguments.profit_condition),
        )
    elseif family === :instantiation
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :values => _cpe_instantiation_values(arguments.values),
        )
    elseif family in (:all_different, :all_equal)
        comparison = _cpe_comparison_arguments!(binder, arguments)
        return _cpe_args(
            :list => comparison.list,
            :lists => comparison.lists,
            :matrix => comparison.matrix,
            :except => get(arguments, :except, nothing),
        )
    elseif family === :ordered
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :lengths => isnothing(arguments.lengths) ? nothing : _cpe_list!(binder, arguments.lengths),
            :operator => arguments.operator,
        )
    elseif family === :lex
        if hasproperty(arguments, :lists)
            lists = Tuple(_cpe_list!(binder, list) for list in arguments.lists)
            return _cpe_args(:lists => lists, :operator => arguments.operator)
        end
        return _cpe_args(:matrix => _cpe_matrix!(binder, arguments.matrix), :operator => arguments.operator)
    elseif family === :slide
        return _cpe_slide_arguments!(binder, arguments)
    elseif family === :extension
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :tuples => _cpe_extension_tuples(arguments.entries),
            :positive => get(arguments, :positive, true),
        )
    elseif family in (:regular, :mdd)
        transitions = map(arguments.transitions) do edge
            (edge[1], _cpe_argument!(binder, edge[2]), edge[3])
        end
        if family === :regular
            start, final = arguments.start, arguments.final
        else
            start = arguments.root
            final = arguments.terminal isa AbstractVector ? arguments.terminal : [arguments.terminal]
        end
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :transitions => transitions,
            :start => start,
            :final => final,
        )
    elseif family in (:count, :nvalues)
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :values => family === :count ? _cpe_list!(binder, arguments.values) : nothing,
            :except => family === :nvalues ? get(arguments, :except, nothing) : nothing,
            :condition => _cpe_condition!(binder, arguments.condition),
        )
    elseif family === :circuit
        return _cpe_args(
            :list => _cpe_list!(binder, arguments.list),
            :size => isnothing(arguments.size) ? nothing : _cpe_argument!(binder, arguments.size),
            :start_index => get(arguments, :start_index, 0),
        )
    end
    throw(ArgumentError("XCSP3.cpe_model does not support constraint family $family"))
end

function _cpe_build_set!(binder, constraint)
    family = constraint.semantic
    family === :cardinality && return _cpe_cardinality!(binder, constraint.arguments)
    arguments = _cpe_core_arguments!(binder, constraint)
    return CPE.XCSP3Core{family}(_cpe_dimension(binder); arguments...)
end

function _cpe_add_constraint!(model, variables, constraint)
    constraint isa XCSP3.CoreConstraint ||
        throw(ArgumentError("XCSP3.cpe_model requires typed core constraints"))
    binder = (variables=variables, positions=Dict{String,Int}(), scope=MOI.VariableIndex[])
    set = _cpe_build_set!(binder, constraint)
    MOI.dimension(set) == length(binder.scope) ||
        throw(DimensionMismatch("CPE function/set dimension mismatch for $(constraint.semantic)"))
    return MOI.add_constraint(model, MOI.VectorOfVariables(binder.scope), set)
end
