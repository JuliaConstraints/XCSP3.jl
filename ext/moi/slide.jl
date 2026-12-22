function _xcsp_cardinality_matrix!(model, arguments, values, choices)
    for (scope, occurs) in XCSP3._cardinality_matrix_lines(arguments)
        for (tracked, occurrence) in zip(arguments.values, occurs)
            terms = MOI.ScalarAffineTerm{Float64}[]
            fixed_count = 0
            for name in scope
                haskey(values, name) || throw(ArgumentError("model references absent integer variable $name"))
                domain = values[name]
                rank = searchsortedfirst(domain, tracked)
                rank <= length(domain) && domain[rank] == tracked || continue
                if length(domain) == 1
                    fixed_count += 1
                else
                    push!(terms, _moi_term(1, choices[name][rank]))
                end
            end
            _xcsp_cardinality_occurrence!(model, terms, fixed_count, occurrence, length(scope), values, choices)
        end
    end
    return nothing
end

function _xcsp_slide_template_affine!(model, template, names, variables, choices, values, domains, max_domain_values)
    template isa XCSP3.CoreConstraint && all(key -> key in ("id", "class"), keys(template.attributes)) ||
        return false
    (; semantic, arguments) = template
    local_values = XCSP3._SlideLookup(values, names)
    local_choices = XCSP3._SlideLookup(choices, names)
    if semantic === :instantiation && hasproperty(arguments, :values)
        _xcsp_fix_instantiation!(model, arguments, XCSP3._SlideLookup(variables, names), local_values)
    elseif semantic === :all_equal
        return _xcsp_affine_all_equal!(model, template, local_values, local_choices)
    elseif semantic === :all_different
        return _xcsp_affine_all_different!(model, template, local_values, local_choices, max_domain_values)
    elseif semantic === :ordered && hasproperty(arguments, :list) && hasproperty(arguments, :lengths)
        _xcsp_ordered_scalars!(model, arguments, local_values, local_choices)
    elseif semantic === :precedence && hasproperty(arguments, :inline)
        _xcsp_affine_precedence!(model, arguments, local_values, local_choices, XCSP3._SlideLookup(domains, names))
    elseif semantic === :count
        return _xcsp_affine_count!(model, arguments, local_values, local_choices, max_domain_values)
    elseif semantic === :nvalues
        return _xcsp_affine_nvalues!(model, arguments, local_values, local_choices, max_domain_values)
    elseif semantic === :cardinality
        if hasproperty(arguments, :matrix)
            _xcsp_cardinality_matrix!(model, arguments, local_values, local_choices)
        else
            return _xcsp_affine_cardinality!(model, arguments, local_values, local_choices)
        end
    elseif semantic in (:minimum, :maximum, :minimum_arg, :maximum_arg) && hasproperty(arguments, :condition)
        return _xcsp_affine_extremum!(model, template, local_values, local_choices, max_domain_values)
    elseif semantic === :element && hasproperty(arguments, :value_form)
        return _xcsp_affine_element!(model, arguments, local_values, local_choices, max_domain_values)
    elseif semantic === :channel && hasproperty(arguments, :first_index)
        _xcsp_channel!(model, arguments, local_values, local_choices)
    else
        return false
    end
    return true
end
