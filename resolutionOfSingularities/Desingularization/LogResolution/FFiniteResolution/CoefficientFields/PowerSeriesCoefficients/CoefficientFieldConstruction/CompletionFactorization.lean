import Desingularization.LogResolution.UniformizationStates.CompletionEmbedding
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_toCompletion_eq (hc : ThickLocalUniformization.IsCompleteValuation w) (z : Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w)
    (hz : ∀ δ : ℝ≥0, 0 < δ → ∃ x : Ω, ‖z - toCompletion w x‖₊ ≤ δ) : ∃ y : Ω, toCompletion w y = z := by
  have hδ : ∀ n : ℕ, (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := fun n => by positivity
  choose x hx using fun n : ℕ => hz _ (hδ n)
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 / ((n : ℝ≥0) + 1) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : 1 / ε < (n : ℝ≥0) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [div_lt_iff₀ hε] at this
    rwa [mul_comm]
  have hcau : ∀ m n : ℕ, w (x m - x n) ≤ max (1 / ((m : ℝ≥0) + 1)) (1 / ((n : ℝ≥0) + 1)) := by
    intro m n
    rw [← nnnorm_toCompletion w, map_sub]
    have : toCompletion w (x m) - toCompletion w (x n) = -(z - toCompletion w (x m)) + (z - toCompletion w (x n)) := by ring
    rw [this]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans ?_
    rw [nnnorm_neg]
    exact max_le_max (hx m) (hx n)
  obtain ⟨y, hy⟩ := hc x fun ε hε => by
    obtain ⟨N, hN⟩ := hsmall ε hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (hcau m n) (max_lt (hN m hm) (hN n hn))⟩
  refine ⟨y, ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← nnnorm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  rw [zero_add]
  obtain ⟨N1, hN1⟩ := hsmall ε hε
  obtain ⟨N2, hN2⟩ := hy ε hε
  set n := max N1 N2
  have : z - toCompletion w y = (z - toCompletion w (x n)) + toCompletion w (x n - y) := by rw [map_sub]; ring
  rw [this]
  refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans
    (max_le ((hx n).trans (hN1 n (le_max_left _ _)).le) ?_)
  rw [nnnorm_toCompletion]
  exact (hN2 n (le_max_right _ _)).le

theorem exists_ringHom_factor_toCompletion {H : Type*} [Field H] (hc : ThickLocalUniformization.IsCompleteValuation w) (jH : H →+* Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w)
    (hz : ∀ y, ∀ δ : ℝ≥0, 0 < δ → ∃ x : Ω, ‖jH y - toCompletion w x‖₊ ≤ δ) :
    ∃ jO : H →+* Ω, ∀ y, toCompletion w (jO y) = jH y := by
  choose f hf using fun y => exists_toCompletion_eq hc (jH y) (hz y)
  have hinj : Function.Injective (toCompletion w) := (toCompletion w).injective
  refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, ?_, ?_⟩, hf⟩
  · exact hinj (by rw [hf, map_one, map_one])
  · intro a b
    exact hinj (by simp only [hf, map_mul])
  · exact hinj (by rw [hf, map_zero, map_zero])
  · intro a b
    exact hinj (by simp only [hf, map_add])

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
