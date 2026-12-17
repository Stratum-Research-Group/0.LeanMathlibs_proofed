import Desingularization.SemistableReduction.StableCharts.ScaledCoeffNormBound
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ScaledCoeffsInChartIffBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L)

theorem normValuation_le_iff (a b : Ω) : normValuation Ω a ≤ normValuation Ω b ↔ ‖a‖ ≤ ‖b‖ := by
  rw [normValuation_apply, normValuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]

theorem localRing_le_of_isToricRefinement {C' : MonomialChart (normValuation Ω) L} (h : IsToricRefinement C C') : C.R ≤ C'.R := h.1.1.1

theorem exists_isToricRefinement_div_laurentMonomial_mem (hToricRefinementMonomial : ExistsToricRefinementMonomial k Ω (normValuation Ω)) {ι : Type*} [Fintype ι] (g : ι → ℕ → C.R) (a : ι → Fin C.r → ℤ)
    (hg : ∀ j π, InUnitBall (normValuation Ω) C.R C.x π → ∀ e, ‖π (g j e)‖ ≤ ‖laurentMonomial C.x (a j)‖) :
    ∃ C' : MonomialChart (normValuation Ω) L, IsToricRefinement C C' ∧ ∀ j e, (g j e : Ω) / laurentMonomial C.x (a j) ∈ C'.R := by
  classical
  have : IsNoetherianRing C.R := C.isNoetherianRing_localRing
  choose E r hr using fun j => exists_eq_sum_mul_of_isNoetherianRing (g j)
  let s₂ : Finset (C.R × (Fin C.r → ℤ)) :=
    Finset.univ.biUnion (fun j => (Finset.range (E j + 1)).image (fun e => (g j e, a j)))
  obtain ⟨C', hT, -, hdiv⟩ := hToricRefinementMonomial L C ∅ s₂ (by simp) (by
    intro p hp π hπ
    simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
    obtain ⟨j, e, -, rfl⟩ := hp
    rw [normValuation_le_iff]; exact hg j π hπ e)
  refine ⟨C', hT, fun j e => ?_⟩
  have hle := localRing_le_of_isToricRefinement C hT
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

end ScaledCoeffsInChartIffBall
end Desingularization.SemistableReduction.FormalFlows
