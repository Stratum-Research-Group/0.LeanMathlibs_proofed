import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
import Desingularization.LogResolution.StableChartRefinement.MonomialDenominatorsTransitivity
import Desingularization.LogResolution.StableChartRefinement.FamilyTransportAlongEq
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.TorusActionMonomialization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement
namespace PushedTower

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_adjoinTuple_self (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (i : Fin j) : T i ∈ adjoinTuple K₀ T :=
  (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)

end

theorem exists_one_lt_mul_lt_one {m : ℕ} (c : Fin m → ℝ≥0) (hc : ∀ l, c l < 1) :
    ∃ ρ₀ : ℝ≥0, 1 < ρ₀ ∧ ∀ l, c l * ρ₀ < 1 := by
  set M : ℝ≥0 := Finset.univ.sup c with hMdef
  have hM : M < 1 := (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0) < 1)).2 fun l _ => hc l
  have hcM : ∀ l, c l ≤ M := fun l => Finset.le_sup (f := c) (Finset.mem_univ l)
  have h1M : (0 : ℝ≥0) < 1 + M := by positivity
  refine ⟨2 / (1 + M), ?_, fun l => ?_⟩
  · rw [lt_div_iff₀ h1M]
    rw [← NNReal.coe_lt_coe] at hM ⊢
    push_cast at hM ⊢
    linarith
  · rw [← mul_div_assoc, div_lt_one h1M]
    have := hcM l
    rw [← NNReal.coe_lt_coe] at hM ⊢
    rw [← NNReal.coe_le_coe] at this
    push_cast at hM ⊢
    linarith

end PushedTower
end PushedRefinement
end Desingularization.LogResolution.PushedBall
