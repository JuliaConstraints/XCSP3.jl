function _xcsp_slide_windows!(model, variables, choices, arguments, values, domains, per_table, remaining,
        max_domain_values; profile = :auto, profiles = Symbol[])
    scanned = 0
    XCSP3._compiled_slide_windows(arguments) do names, template
        if profile in (:auto, :moi_affine)
            if _xcsp_affine_sum!(model, template, values, choices, name -> get(names, name, name))
                _xcsp_record_profile!(profiles, :moi_affine)
                return
            end
            if _xcsp_affine_reification!(model, template, values, choices, names)
                _xcsp_record_profile!(profiles, :moi_affine)
                return
            end
            if _xcsp_slide_template_affine!(model, template, names, variables, choices, values, domains,
                    max_domain_values)
                _xcsp_record_profile!(profiles, :moi_affine)
                return
            end
            comparison = _xcsp_window_comparison(template, names, values, choices)
            if comparison !== nothing
                affine = comparison.affine
                lo, hi = comparison.interval
                lower = isnothing(lo) ? affine.lower : max(affine.lower, lo - affine.constant)
                upper = isnothing(hi) ? affine.upper : min(affine.upper, hi - affine.constant)
                intervals = comparison.requires_inside ? ((lower, upper),) :
                    ((nothing, lower - 1), (upper + 1, nothing))
                _xcsp_packing_intervals!(model, affine.terms, affine.lower, affine.upper, intervals, 0, nothing)
                _xcsp_record_profile!(profiles, :moi_affine)
                return
            end
        end
        profile in (:auto, :moi_window_tables) ||
            throw(ArgumentError("profile $profile cannot lower every slide window affinely"))
        scope = _xcsp_window_scope((template,), names, domains)
        local_domains = XCSP3._SlideLookup(domains, names)
        table = _xcsp_moi_rows(scope, values, min(per_table, remaining - scanned)) do assignment
            XCSP3._verify_core_constraint(template, XCSP3._SlideLookup(assignment, names), local_domains)
        end
        _moi_table!(model, variables, nothing, (names = scope, rows = table.rows, kind = "supports"))
        scanned += table.count
        _xcsp_record_profile!(profiles, :moi_window_tables)
    end
    return scanned
end
