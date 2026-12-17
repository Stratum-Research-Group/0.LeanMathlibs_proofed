import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.MonomialPullback
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.VerticalLocalToric
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.MonomialPullback
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.BoundaryOrders Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {X : ModelSpace vk K} {π₀ : IdealSheaf vk K}

theorem isCoherentIdealSheaf_pullback (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hG : IsGoodAtVerticalPoints X π₀ W) : IsCoherentIdealSheaf W (pullback X π₀) :=
  (hI.pull_idl hG.1 (ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hG.2.2.1) hG.2.2.2.1 hG.2.1).1

theorem pullback_subset (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hG : IsGoodAtVerticalPoints X π₀ W) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    pullback X π₀ R ⊆ R :=
  ModelProperties.apply_subset (ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hG.2.2.1) (isCoherentIdealSheaf_pullback hI hG) hR

theorem one_mem_monomials (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hG : IsGoodAtVerticalPoints X π₀ W) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    (1 : K) ∈ monomials (pullback X π₀) R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨pullback_subset hI hG hR hf, 1, mem_span_singleton.2 ⟨⟨f, pullback_subset hI hG hR hf⟩, by simp⟩⟩⟩

theorem mem_monomials_of_le (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hG : IsGoodAtVerticalPoints X π₀ W) {R ξ : Subalgebra vk.integer K} (hR : R ∈ W)
    (hξ : ξ ∈ W) (h : R ≤ ξ) {m : K} (hm : m ∈ monomials (pullback X π₀) R) : m ∈ monomials (pullback X π₀) ξ := by
  refine ⟨h hm.1, hm.2.1, ?_⟩
  rw [hI.gen hG.2.2.1 (isCoherentIdealSheaf_pullback hI hG) hR hξ h]
  exact span_subset_radical_singleton (h hm.1) (fun f hf => radical_subset_radical_of_le h (hm.2.2 hf))

end

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.MonomialPullback
