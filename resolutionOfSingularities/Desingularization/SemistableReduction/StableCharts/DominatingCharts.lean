import Desingularization.SemistableReduction.StableCharts.ChartTowerCommutators
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
import Desingularization.SemistableReduction.StableCharts.HenselizationSubalgebras
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.StableCharts.DenseValueGroup
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_chart_dominating_adapted {K : IntermediateField k Ω} (hE : HasLocalMonomialization (normValuation Ω) K)
    (C : MonomialChart (normValuation Ω) K) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ C' : MonomialChart (normValuation Ω) K, C.IsDominatedBy C' ∧ ∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ := by
  classical
  obtain ⟨B, hB, hR⟩ := C.exists_isAffineModel_localRing_eq
  obtain ⟨C', hD, hS⟩ := hE B hB (Ψ ∪ Finset.univ.image C.x) (by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hΨ ψ h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨C.mem_field_of_mem_localRing (C.x_mem i).1, C.monomialCoordinates_ne_zero i⟩)
  refine ⟨C', ⟨?_, fun i => (hS _ (by simp)).1⟩, fun ψ hψ => hS ψ (by simp [hψ])⟩
  refine MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hD ?_ (fun g hg => MonomialChart.HasMonomialDenominator.of_mem (by rw [hR]; exact le_localizationAtCenterSubalgebra B hg))
  rw [hR, ← C'.localizationAtCenterSubalgebra_localRing]
  exact localizationAtCenterSubalgebra_mono hD.1

theorem exists_chart_dominating_pair (hO : LocalMonomializationSingleModelAndDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasLocalMonomialization (normValuation Ω) K)
    (C₁ C₂ : MonomialChart (normValuation Ω) K) : ∃ C : MonomialChart (normValuation Ω) K, C₁.IsDominatedBy C ∧ C₂.IsDominatedBy C :=
  (hO K).2 hE C₁ C₂

theorem exists_chart_dominating_finset (hO : LocalMonomializationSingleModelAndDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasLocalMonomialization (normValuation Ω) K)
    {ι : Type*} (s : Finset ι) (Cs : ι → MonomialChart (normValuation Ω) K) (C : MonomialChart (normValuation Ω) K) :
    ∃ C' : MonomialChart (normValuation Ω) K, C.IsDominatedBy C' ∧ ∀ i ∈ s, (Cs i).IsDominatedBy C' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C, MonomialChart.IsDominatedBy.refl C, by simp⟩
  | insert j s _ ih =>
    obtain ⟨C', h1, h2⟩ := ih
    obtain ⟨C'', h3, h4⟩ := exists_chart_dominating_pair hO hE C' (Cs j)
    refine ⟨C'', h1.trans h3, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h4
    · exact (h2 i hi).trans h3

theorem productChartRing_mono {K : IntermediateField k Ω} {C C' : MonomialChart (normValuation Ω) K} (h : C.IsDominatedBy C') {N : ℕ} (a : Fin N → Ω) :
    productChartRing C a ≤ productChartRing C' a := localizationAtCenterSubalgebra_mono (sup_le_sup_right h.localRing_le _)

theorem localHenselization_productChartRing_mono {K : IntermediateField k Ω} {C C' : MonomialChart (normValuation Ω) K} (h : C.IsDominatedBy C') {N : ℕ} (a : Fin N → Ω) :
    localHenselization (normValuation Ω) (productChartRing C a) ⊆ localHenselization (normValuation Ω) (productChartRing C' a) := LocalHenselizationToricRefinement.localHenselization_mono (productChartRing_mono h a)

end DominatingCharts
end Desingularization.SemistableReduction.FormalFlows
