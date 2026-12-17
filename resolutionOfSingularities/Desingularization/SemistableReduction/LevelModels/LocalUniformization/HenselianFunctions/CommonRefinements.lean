import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DenseValueGroup
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra
namespace EventuallyOnCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_refinement_isAdaptedMonomial {K : IntermediateField k Ω} (hE : HasMonomialLocalUniformization (normValuation Ω) K)
    (C : ValuationChart (normValuation Ω) K) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ C' : ValuationChart (normValuation Ω) K, C.IsRefinedBy C' ∧ ∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ := by
  classical
  obtain ⟨B, hB, hR⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨C', hD, hS⟩ := hE B hB (Ψ ∪ Finset.univ.image C.x) (by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hΨ ψ h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨C.mem_field_of_mem_ring (C.x_mem i).1, C.boundaryCoord_ne_zero i⟩)
  refine ⟨C', ⟨?_, fun i => (hS _ (by simp)).1⟩, fun ψ hψ => hS ψ (by simp [hψ])⟩
  refine ValuationChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hD ?_ (fun g hg => ValuationChart.HasMonomialDenominator.of_mem (by rw [hR]; exact le_centerSubalgebra B hg))
  rw [hR, ← C'.centerSubalgebra_ring]; exact centerSubalgebra_mono hD.1

theorem exists_common_refinement (hO : LocalUniformizationOneRingDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasMonomialLocalUniformization (normValuation Ω) K)
    (C₁ C₂ : ValuationChart (normValuation Ω) K) : ∃ C : ValuationChart (normValuation Ω) K, C₁.IsRefinedBy C ∧ C₂.IsRefinedBy C :=
  (hO K).2 hE C₁ C₂

theorem exists_common_refinement_finset (hO : LocalUniformizationOneRingDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasMonomialLocalUniformization (normValuation Ω) K)
    {ι : Type*} (s : Finset ι) (Cs : ι → ValuationChart (normValuation Ω) K) (C : ValuationChart (normValuation Ω) K) :
    ∃ C' : ValuationChart (normValuation Ω) K, C.IsRefinedBy C' ∧ ∀ i ∈ s, (Cs i).IsRefinedBy C' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C, ValuationChart.IsRefinedBy.refl C, by simp⟩
  | insert j s _ ih =>
    obtain ⟨C', h1, h2⟩ := ih
    obtain ⟨C'', h3, h4⟩ := exists_common_refinement hO hE C' (Cs j)
    refine ⟨C'', h1.trans h3, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h4
    · exact (h2 i hi).trans h3

theorem productChartRing_mono {K : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) K} (h : C.IsRefinedBy C') {N : ℕ} (a : Fin N → Ω) :
    productChartRing C a ≤ productChartRing C' a := centerSubalgebra_mono (sup_le_sup_right h.ring_le _)

theorem localHenselization_productChartRing_mono {K : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) K} (h : C.IsRefinedBy C') {N : ℕ} (a : Fin N → Ω) :
    localHenselization (normValuation Ω) (productChartRing C a) ⊆ localHenselization (normValuation Ω) (productChartRing C' a) := HenselizationSubalgebra.localHenselization_mono (productChartRing_mono h a)

end EventuallyOnCharts
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
