import Foliation.Curves.Local.Derivations.BoundedDerivationsKillingRank

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

open Derivations in

theorem maxThickTowerDerivationStructure (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F)
    (hK5 : Algebra.KurschakCompletionAlgClosed.{u}) (hD8 : ExistsChartSmallEtaWithRequirements K F) (h10 : ChartDerivationLatticeBasis K F) (h14 : ChartDerivationsMonomialAndBounded K F) :
    MaxThickTowerDerivationStructure K F := by
  haveI := h.1.2.1
  exact ⟨fun T hT hth => exists_maxThick_extending h T hT hth,
    fun T hT => dense_field_of_isMaximalThick h hK5 hT,
    fun T hT => existsUnique_boundedExtension_of_isMaximalThick h hK5 h14 hT,
    fun T hT => finrank_boundedDerivations_eq h hK5 h14 hD8 h10 hT,
    fun T T' hT hth hT' j hj => finrank_boundedDerivationsKilling_add_card h hK5 h14 hD8 h10 T T' hT hth hT' j hj,
    fun θ => mem_boundedDerivations_iff θ,
    fun θ _ hh => derivationOrder_smul θ hh,
    fun θ θ' => min_derivationOrder_le_add θ θ',
    fun θ θ' hθ hθ' => ⟨lie_mem_boundedDerivations hθ hθ', derivationOrder_add_le_lie θ θ'⟩⟩

end Foliation.Curves.Local.Derivations
