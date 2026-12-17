import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.TwistIsometry
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_dominating_adapted {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κg) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ C' : ValuationChart (normValuation Ω) K, C.IsDominatedBy C' ∧ ∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ := by
  classical
  obtain ⟨B, hB, hR'⟩ := hC
  have hR : C.R = centerSubalgebra (normValuation Ω) B := SetLike.coe_injective (by rw [hR', coe_centerSubalgebra])
  obtain ⟨C', -, hD, hS⟩ := hE B hB (Ψ ∪ Finset.univ.image C.x) (by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hΨ ψ h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨C.mem_of_mem_centerRing (C.x_mem i).1, C.monomialCoords_ne_zero i⟩)
  refine ⟨C', ⟨?_, fun i => (hS _ (by simp)).1⟩, fun ψ hψ => hS ψ (by simp [hψ])⟩
  refine ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn hD ?_
    (fun g hg => ValuationChart.HasMonomialDenIn.of_mem (by rw [hR]; exact le_centerSubalgebra B hg))
  rw [hR, ← C'.centerSubalgebra_centerRing]
  exact centerSubalgebra_mono hD.1

theorem exists_dominating_pair (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (C₁ C₂ : ValuationChart (normValuation Ω) K) (h₁ : C₁.IsCenterOfFiniteType κg) (h₂ : C₂.IsCenterOfFiniteType κg) :
    ∃ C : ValuationChart (normValuation Ω) K, C.IsCenterOfFiniteType κg ∧ C₁.IsDominatedBy C ∧ C₂.IsDominatedBy C :=
  (hO κg K).2 hE C₁ C₂ h₁ h₂

theorem exists_dominating_finset (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K)
    {ι : Type*} (s : Finset ι) (Cs : ι → ValuationChart (normValuation Ω) K) (hCs : ∀ i, (Cs i).IsCenterOfFiniteType κg) (C : ValuationChart (normValuation Ω) K)
    (hC : C.IsCenterOfFiniteType κg) : ∃ C' : ValuationChart (normValuation Ω) K, C'.IsCenterOfFiniteType κg ∧ C.IsDominatedBy C' ∧ ∀ i ∈ s, (Cs i).IsDominatedBy C' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C, hC, ValuationChart.IsDominatedBy.refl C, by simp⟩
  | insert j s _ ih =>
    obtain ⟨C', h0, h1, h2⟩ := ih
    obtain ⟨C'', h5, h3, h4⟩ := exists_dominating_pair hO hE C' (Cs j) h0 (hCs j)
    refine ⟨C'', h5, h1.trans h3, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h4
    · exact (h2 i hi).trans h3

theorem centerSubalgebraAdjoin_mono {K : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) K} (h : C.IsDominatedBy C') {N : ℕ} (a : Fin N → Ω) :
    centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a := centerSubalgebra_mono (sup_le_sup_right h.centerRing_le _)

theorem localHenselization_centerSubalgebraAdjoin_mono {K : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) K} (h : C.IsDominatedBy C') {N : ℕ} (a : Fin N → Ω) :
    localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) ⊆ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C' a) := LocalHenselization.localHenselization_mono (centerSubalgebraAdjoin_mono h a)

end DominatingCharts
end Desingularization.LogResolution.PushedBall
