import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ValuationInvariants
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_algebraMap_le_one (c : valuationRing k w) : algebraMap (valuationRing k w) Ω c = algebraMap k Ω (c : k) := rfl

theorem valuation_le_one (c : valuationRing k w) : w (algebraMap (valuationRing k w) Ω c) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 c.2

theorem valuation_adjoin_le_one {S : Set Ω} (h : ∀ x ∈ S, w x ≤ 1) :
    ∀ f ∈ Algebra.adjoin (valuationRing k w) S, w f ≤ 1 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact valuation_le_one c
  | add x y _ _ hx hy => exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem adjoin_subset_integer (F : IntermediateField k Ω) {S : Set Ω} (h : S ⊆ F) :
    (Algebra.adjoin (valuationRing k w) S : Set Ω) ⊆ F := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact h hx
  | algebraMap c => exact F.algebraMap_mem (c : k)
  | add x y _ _ hx hy => exact F.add_mem hx hy
  | mul x y _ _ hx hy => exact F.mul_mem hx hy

theorem valuation_natCast_eq_one (p : ℕ) [Fact p.Prime] [CharP Ω p] (n : ℕ) (hn : (n : Ω) ≠ 0) :
    w (n : Ω) = 1 := by
  have hp : p.Prime := Fact.out
  have h1 : ((n : ZMod p)) ^ p = n := ZMod.pow_card _
  have h2 : ((n : Ω)) ^ p = n := by
    have := congrArg (ZMod.castHom (dvd_refl p) Ω) h1
    rwa [map_pow, map_natCast] at this
  have h3 : (n : Ω) ^ (p - 1) = 1 := by
    have : (n : Ω) ^ (p - 1) * n = 1 * n := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, h2, one_mul]
    exact mul_right_cancel₀ hn this
  have h4 : w (n : Ω) ^ (p - 1) = 1 := by rw [← map_pow, h3, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 h4

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin
