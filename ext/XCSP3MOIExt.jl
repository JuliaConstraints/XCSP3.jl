module XCSP3MOIExt

import XCSP3
import MathOptInterface as MOI

const _XCSP_MOI_PROFILES = (:auto, :moi_affine, :moi_bounded_table, :moi_pair_tables,
    :moi_window_tables, :moi_layered_flow)

_fail(code, message) = throw(ArgumentError(string(code, ": ", message)))
_is_integer(value) = value isa Integer && !(value isa Bool)

function _xcsp_record_profile!(profiles, profile)
    profile in profiles || push!(profiles, profile)
    return nothing
end

include("moi/primitives.jl")
include("moi/objectives.jl")
include("moi/domains.jl")
include("moi/comparisons.jl")
include("moi/connection.jl")
include("moi/counting.jl")
include("moi/scheduling.jl")
include("moi/slide.jl")
include("moi/logic.jl")
include("moi/graphs.jl")
include("moi/tables.jl")
include("moi/windows.jl")
include("moi/patterns.jl")
include("moi/lowering.jl")

function _xcsp_moi_limit(value, name; allow_zero=false)
    value isa Integer && !(value isa Bool) || throw(ArgumentError("invalid $name"))
    lower_ok = allow_zero ? value >= 0 : value > 0
    lower_ok && value <= typemax(Int) || throw(ArgumentError("invalid $name"))
    return Int(value)
end

function _xcsp_empty_model(instance, names)
    model = MOI.Utilities.Model{Float64}()
    variables = Dict{String,MOI.VariableIndex}()
    for name in names
        variable = MOI.add_variable(model)
        variables[name] = variable
        MOI.set(model, MOI.VariableName(), variable, name)
    end
    _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
    return (; model, variables, profiles=Symbol[], scanned_tuples=0)
end

function _xcsp_integer_model(instance, names, domains, layouts; profile, profiles,
        max_domain_values, max_table_tuples, max_total_tuples, max_grammar_work, max_bound_pairs)
    objectives = instance.objectives
    is_cop = instance.type == "COP"
    combination = XCSP3._objective_combination(instance)
    if is_cop
        !isnothing(objectives) && !isempty(objectives) ||
            throw(ArgumentError("a COP requires objectives"))
        combination === :scalar ||
            throw(ArgumentError("moi_model currently requires a scalar COP objective"))
    else
        isnothing(objectives) || isempty(objectives) ||
            throw(ArgumentError("a CSP cannot contain objectives"))
    end
    constraints = nothing
    search_domains = domains
    if !(domains isa Dict{String,XCSP3.Domain}) &&
            any(domain -> domain isa XCSP3._UnboundedSolutionDomain, Base.values(domains))
        constraints = XCSP3._prepare_integer_constraints(instance, layouts, domains;
            max_grammar_work, max_relaxed_entries=max_total_tuples)
        search_domains = XCSP3._finite_integer_search_domains((; names, domains, constraints);
            max_bound_pairs, check_time=Returns(nothing))
        isnothing(search_domains) && throw(ArgumentError(
            "XCSP3 lowering requires finite integer domains or finite bounds implied by affine constraints"))
        if any(isempty, Base.values(search_domains))
            foreach(constraint -> XCSP3._validate_constraint_domains(constraint, domains), constraints)
            return _xcsp_empty_model(instance, names)
        end
    end
    values = _xcsp_domain_values(names, search_domains, max_domain_values)
    any(isempty, Base.values(values)) && return _xcsp_empty_model(instance, names)
    model = MOI.Utilities.Model{Float64}()
    (; variables, source_variables, choices) = _xcsp_indexed_variables!(model, names, values)
    scanned = 0
    if isnothing(constraints)
        constraints = XCSP3._prepare_integer_constraints(instance, layouts, domains;
            max_grammar_work, max_relaxed_entries=max_total_tuples)
    end
    foreach(constraint -> XCSP3._validate_constraint_domains(constraint, domains), constraints)
    pending = reverse!(Vector{XCSP3.AbstractConstraint}(constraints))
    while !isempty(pending)
        constraint = pop!(pending)
        remaining = max_total_tuples - scanned
        remaining >= 0 || _fail("moi_table_limit", "The total XCSP3 tuple budget is exhausted.")
        scanned += _xcsp_lower_constraint!(model, variables, choices, constraint, values, domains,
            pending, profile, profiles, max_domain_values, max_table_tuples, remaining)
    end
    if is_cop
        objective = only(objectives)
        decode(encoded) = Dict(name => values[name][encoded[name]] for name in names)
        objective_ready = false
        if profile in (:auto, :moi_affine)
            score = _xcsp_direct_objective!(model, objective, values, choices, layouts, decode,
                max_domain_values)
            if !isnothing(score)
                objective_ready = true
                _xcsp_record_profile!(profiles, :moi_affine)
            else
                blocks = _xcsp_lexicographic_blocks!(model, objective, choices, layouts)
                if !isnothing(blocks)
                    objective_ready = true
                    _xcsp_record_profile!(profiles, :moi_affine)
                end
            end
        end
        if !objective_ready
            profile === :moi_affine && _xcsp_profile_error(profile)
            profile in (:moi_pair_tables, :moi_window_tables, :moi_layered_flow) &&
                _xcsp_profile_error(profile)
            evaluate = XCSP3._objective_evaluator(objective, layouts)
            scope = _xcsp_objective_scope(objective, layouts, domains)
            table = _xcsp_table_objective!(model, variables, objective, evaluate, scope, values,
                min(max_table_tuples, max_total_tuples - scanned), decode)
            scanned += table.count
            _xcsp_record_profile!(profiles, :moi_bounded_table)
        end
    end
    return (; model, variables=source_variables, profiles, scanned_tuples=scanned)
end

"""
    XCSP3.moi_model(instance; profile=:auto, kwargs...)

Build a finite integer XCSP3 model in `MOI.Utilities.Model{Float64}` without a
solver. Source variables contain their original XCSP3 values. `profiles`
records the formulations actually used and `scanned_tuples` counts enumerated
table and flow candidates.
"""
function XCSP3.moi_model(instance::XCSP3.Instance; profile=:auto, kwargs...)
    profile isa Symbol && profile in _XCSP_MOI_PROFILES ||
        throw(ArgumentError("expected :auto or one of $(_XCSP_MOI_PROFILES[2:end])"))
    options = (; kwargs...)
    allowed = (:max_variables, :max_domain_values, :max_table_tuples, :max_total_tuples,
        :max_grammar_work, :max_bound_pairs)
    for name in keys(options)
        name in allowed || throw(ArgumentError("unsupported moi_model keyword $name"))
    end
    max_variables = _xcsp_moi_limit(get(options, :max_variables, 10000), :max_variables)
    max_domain_values = _xcsp_moi_limit(get(options, :max_domain_values, 100000), :max_domain_values)
    max_table_tuples = _xcsp_moi_limit(get(options, :max_table_tuples, 10000), :max_table_tuples)
    max_total_tuples = _xcsp_moi_limit(get(options, :max_total_tuples, 100000), :max_total_tuples)
    max_grammar_work = _xcsp_moi_limit(get(options, :max_grammar_work, XCSP3._DEFAULT_GRAMMAR_WORK),
        :max_grammar_work; allow_zero=true)
    max_bound_pairs = _xcsp_moi_limit(get(options, :max_bound_pairs, XCSP3._DEFAULT_INTEGER_BOUND_PAIRS),
        :max_bound_pairs; allow_zero=true)
    XCSP3._validate_grammar_work(max_grammar_work)
    XCSP3._validate_integer_bound_pairs(max_bound_pairs)
    instance.type in ("QSTR", "TCSP") &&
        throw(ArgumentError("temporal XCSP3 models are not supported by moi_model"))
    XCSP3._has_real_variables(instance) &&
        throw(ArgumentError("real XCSP3 variables are not supported by moi_model"))
    XCSP3._has_graph_variables(instance) &&
        throw(ArgumentError("graph XCSP3 variables are not supported by moi_model"))
    XCSP3._has_set_model(instance) &&
        throw(ArgumentError("set XCSP3 variables are not supported by moi_model"))
    XCSP3._has_symbolic_variables(instance) &&
        throw(ArgumentError("symbolic XCSP3 variables are not supported by moi_model"))
    instance.type in ("CSP", "COP") || throw(ArgumentError("expected an integer CSP or COP"))
    source = deepcopy(instance)
    layouts = XCSP3._solution_array_layouts(source)
    domain_type = XCSP3._integer_witness_domain_type(source)
    names, domains = XCSP3._integer_model_domains(domain_type, source, layouts, max_variables)
    profiles = Symbol[]
    return _xcsp_integer_model(source, names, domains, layouts; profile, profiles,
        max_domain_values, max_table_tuples, max_total_tuples, max_grammar_work, max_bound_pairs)
end

end
