"""Canonical JuliaConstraints semantic identity for supported MOI/CP set types."""
XCSP3.semantic_id(::Type{<:MOI.AllDifferent}) = :all_different
XCSP3.semantic_id(::MOI.AllDifferent) = :all_different
"""Variant within a canonical JuliaConstraints semantic family."""
XCSP3.semantic_variant(::Type{<:MOI.AllDifferent}) = :standard
XCSP3.semantic_variant(::MOI.AllDifferent) = :standard

XCSP3.semantic_id(::Type{<:CPE.AllDifferentExceptConstants}) = :all_different
XCSP3.semantic_id(::CPE.AllDifferentExceptConstants) = :all_different
XCSP3.semantic_variant(::Type{<:CPE.AllDifferentExceptConstants}) = :except_constants
XCSP3.semantic_variant(::CPE.AllDifferentExceptConstants) = :except_constants

XCSP3.semantic_id(::Type{<:XCSP3AllDifferent}) = :all_different
XCSP3.semantic_id(::XCSP3AllDifferent) = :all_different
XCSP3.semantic_variant(::Type{<:XCSP3AllDifferent}) = :xcsp3
XCSP3.semantic_variant(::XCSP3AllDifferent) = :xcsp3

XCSP3.semantic_id(::Type{<:XCSP3Sum}) = :sum
XCSP3.semantic_id(::XCSP3Sum) = :sum
XCSP3.semantic_variant(::Type{<:XCSP3Sum}) = :xcsp3
XCSP3.semantic_variant(::XCSP3Sum) = :xcsp3

for (set_type, identity) in ((XCSP3Count, :count), (XCSP3NValues, :nvalues),
        (XCSP3Cardinality, :cardinality))
    @eval begin
        XCSP3.semantic_id(::Type{<:$set_type}) = $(QuoteNode(identity))
        XCSP3.semantic_id(::$set_type) = $(QuoteNode(identity))
        XCSP3.semantic_variant(::Type{<:$set_type}) = :xcsp3
        XCSP3.semantic_variant(::$set_type) = :xcsp3
    end
end

XCSP3.semantic_id(::Type{<:CPE.CumulativeResource}) = :cumulative
XCSP3.semantic_id(::CPE.CumulativeResource) = :cumulative
XCSP3.semantic_variant(::Type{CPE.CumulativeResource{CPE.NO_DEADLINE_CUMULATIVE_RESOURCE}}) = :fixed_lengths
XCSP3.semantic_variant(::Type{CPE.CumulativeResource{CPE.VARIABLE_DEADLINE_CUMULATIVE_RESOURCE}}) =
    :variable_deadlines
XCSP3.semantic_variant(set::CPE.CumulativeResource) = XCSP3.semantic_variant(typeof(set))

"""Version of the stable semantic-identity contract."""
XCSP3.semantic_version(::Type) = v"1.0.0"
XCSP3.semantic_version(value) = XCSP3.semantic_version(typeof(value))

XCSP3.semantic_id(::Type{<:XCSP3Core{K}}) where {K} = K
XCSP3.semantic_id(::XCSP3Core{K}) where {K} = K
XCSP3.semantic_variant(::Type{<:XCSP3Core}) = :xcsp3
XCSP3.semantic_variant(::XCSP3Core) = :xcsp3
