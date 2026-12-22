function _xcsp_bounded_table!(model, variables, constraint, values, domains, per_table, remaining)
    found = Set{String}()
    _xcsp_scope!(found, constraint, domains)
    scope = sort!(collect(found))
    table = _xcsp_moi_rows(assignment -> XCSP3._verify_core_constraint(constraint, assignment, domains),
        scope, values, min(per_table, remaining))
    _moi_table!(model, variables, nothing, (names = scope, rows = table.rows, kind = "supports"))
    return table.count
end

function _xcsp_affine_constraint!(model, variables, choices, constraint, values, domains,
        max_domain_values, pending)
    if constraint isa XCSP3.CoreConstraint
        (; semantic, arguments) = constraint
        if semantic === :instantiation
            _xcsp_fix_instantiation!(model, arguments, variables, values)
            return true
        elseif semantic === :channel
            _xcsp_channel!(model, arguments, values, choices)
            return true
        elseif semantic === :bin_packing
            return _xcsp_affine_bin_packing!(model, arguments, values, choices)
        elseif semantic === :knapsack
            return _xcsp_affine_knapsack!(model, arguments, values, choices)
        elseif semantic === :cumulative
            return _xcsp_affine_cumulative!(model, arguments, values, choices, max_domain_values)
        elseif semantic in (:minimum, :maximum, :minimum_arg, :maximum_arg)
            return _xcsp_affine_extremum!(model, constraint, values, choices, max_domain_values)
        elseif semantic === :element && hasproperty(arguments, :value_form)
            return _xcsp_affine_element!(model, arguments, values, choices, max_domain_values)
        elseif semantic === :precedence && hasproperty(arguments, :inline)
            _xcsp_affine_precedence!(model, arguments, values, choices, domains)
            return true
        elseif semantic === :no_overlap
            return _xcsp_affine_no_overlap!(model, arguments, values, choices, max_domain_values)
        elseif semantic in (:slide, :seqbin, :sequence, :stretch, :regular, :mdd,
                :extension, :all_distant, :flow)
            return false
        end
    end
    _xcsp_affine_clause!(model, constraint, values, choices) && return true
    _xcsp_affine_sum!(model, constraint, values, choices) && return true
    _xcsp_affine_reification!(model, constraint, values, choices) && return true
    if constraint isa XCSP3.CoreConstraint && constraint.semantic === :and
        append!(pending, Iterators.reverse(constraint.arguments.children))
        return :decompose
    end
    _xcsp_affine_all_different!(model, constraint, values, choices, max_domain_values) && return true
    _xcsp_affine_all_equal!(model, constraint, values, choices) && return true
    if constraint isa XCSP3.CoreConstraint
        (; semantic, arguments) = constraint
        if semantic === :count
            return _xcsp_affine_count!(model, arguments, values, choices, max_domain_values)
        elseif semantic === :nvalues
            return _xcsp_affine_nvalues!(model, arguments, values, choices, max_domain_values)
        elseif semantic === :cardinality
            if hasproperty(arguments, :matrix)
                _xcsp_cardinality_matrix!(model, arguments, values, choices)
                return true
            end
            return _xcsp_affine_cardinality!(model, arguments, values, choices)
        elseif semantic in (:lex, :ordered) &&
                (hasproperty(arguments, :lists) || hasproperty(arguments, :matrix))
            _xcsp_lex_collections!(model, arguments, values, choices)
            return true
        elseif semantic === :ordered
            hasproperty(arguments, :list) || return false
            _xcsp_ordered_scalars!(model, arguments, values, choices)
            return true
        elseif semantic === :circuit
            _xcsp_single_circuit!(model, arguments, values, choices)
            return true
        end
    end
    return false
end

function _xcsp_profile_error(profile)
    throw(ArgumentError("profile $profile cannot lower this XCSP3 constraint"))
end

function _xcsp_lower_constraint!(model, variables, choices, constraint, values, domains, pending,
        profile, profiles, max_domain_values, per_table, remaining)
    semantic = constraint isa XCSP3.CoreConstraint ? constraint.semantic : nothing
    if semantic === :slide && profile in (:auto, :moi_affine, :moi_window_tables)
        return _xcsp_slide_windows!(model, variables, choices, constraint.arguments, values, domains,
            per_table, remaining, max_domain_values; profile, profiles)
    end
    if semantic in (:regular, :mdd) && profile in (:auto, :moi_layered_flow)
        scanned = _xcsp_language_flow!(model, variables, constraint.arguments.prepared, values,
            per_table, remaining)
        _xcsp_record_profile!(profiles, :moi_layered_flow)
        return scanned
    end
    if semantic === :extension && !hasproperty(constraint.arguments, :hybrid) &&
            profile in (:auto, :moi_bounded_table)
        limit = min(per_table, remaining)
        if constraint.arguments.positive
            result = _xcsp_supports!(model, variables, choices, constraint.arguments, values, limit;
                native=false)
            scanned = result.scanned
        else
            scanned = _xcsp_conflict_patterns!(model, choices, constraint.arguments, values, limit)
        end
        _xcsp_record_profile!(profiles, :moi_bounded_table)
        return scanned
    end
    if profile in (:auto, :moi_affine)
        lowered = _xcsp_affine_constraint!(model, variables, choices, constraint, values, domains,
            max_domain_values, pending)
        lowered === :decompose && return 0
        if lowered === true
            _xcsp_record_profile!(profiles, :moi_affine)
            return 0
        end
    end
    profile === :moi_affine && _xcsp_profile_error(profile)
    if semantic === :no_overlap && profile in (:auto, :moi_pair_tables)
        count = _xcsp_no_overlap_tables!(model, variables, constraint.arguments, values, domains,
            per_table, remaining; force=profile === :moi_pair_tables)
        if !isnothing(count)
            _xcsp_record_profile!(profiles, :moi_pair_tables)
            return count
        end
        profile === :moi_pair_tables && _xcsp_profile_error(profile)
    end
    profile in (:moi_pair_tables, :moi_window_tables, :moi_layered_flow) &&
        _xcsp_profile_error(profile)
    scanned = _xcsp_bounded_table!(model, variables, constraint, values, domains, per_table, remaining)
    _xcsp_record_profile!(profiles, :moi_bounded_table)
    return scanned
end
