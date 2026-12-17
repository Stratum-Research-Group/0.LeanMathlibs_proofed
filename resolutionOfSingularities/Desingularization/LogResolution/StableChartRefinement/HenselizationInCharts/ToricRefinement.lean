import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PowerScaledCoefficients
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem centerRing_le_of_isToricRefinement {C' : ValuationChart (normValuation Ω) L} (h : IsToricRefinement C C') : C.R ≤ C'.R := h.1.1.1

theorem exists_isToricRefinement_div_laurentMonomial_mem (hN : IsNoetherianRing C.R) (hToricMonomializationOnBall : ToricMonomializationOnBall k Ω) {ι : Type*} [Fintype ι] (g : ι → ℕ → C.R) (a : ι → Fin C.r → ℤ)
    (hg : ∀ j π, IsInUnitBall C.R C.x π → ∀ e, ‖π (g j e)‖ ≤ ‖laurentMonomial C.x (a j)‖) :
    ∃ C' : ValuationChart (normValuation Ω) L, IsToricRefinement C C' ∧ ∀ j e, (g j e : Ω) / laurentMonomial C.x (a j) ∈ C'.R := by
  classical
  choose E r hr using fun j => exists_eq_sum_mul_of_isNoetherianRing (g j)
  let s₂ : Finset (C.R × (Fin C.r → ℤ)) :=
    Finset.univ.biUnion (fun j => (Finset.range (E j + 1)).image (fun e => (g j e, a j)))
  obtain ⟨C', hT, -, hdiv⟩ := hToricMonomializationOnBall L C ∅ s₂ (by simp) (by
    intro p hp π hπ
    simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
    obtain ⟨j, e, -, rfl⟩ := hp
    exact hg j π hπ e)
  refine ⟨C', hT, fun j e => ?_⟩
  have hle := centerRing_le_of_isToricRefinement C hT
  have hgen : ∀ i : Fin (E j + 1), (g j i : Ω) / laurentMonomial C.x (a j) ∈ C'.R := by
    intro i
    refine hdiv (g j i, a j) ?_
    simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨j, i, Finset.mem_range.2 i.2, rfl⟩
  rw [hr j e]
  push_cast
  rw [Finset.sum_div]
  refine Subalgebra.sum_mem _ (fun i _ => ?_)
  rw [mul_div_assoc]
  exact Subalgebra.mul_mem _ (hle (r j e i).2) (hgen i)

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
