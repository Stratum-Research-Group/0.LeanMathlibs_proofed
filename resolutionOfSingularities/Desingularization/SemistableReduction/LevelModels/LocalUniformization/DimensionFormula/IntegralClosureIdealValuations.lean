import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def toValuationSubring (O : Subalgebra vk.integer K) (h : IsValuationSubalgebra O) : ValuationSubring K := ValuationSubring.ofSubring O.toSubring h

theorem valuation_le_one_iff_mem {O : Subalgebra vk.integer K} (h : IsValuationSubalgebra O) {x : K} : (toValuationSubring O h).valuation x ≤ 1 ↔ x ∈ O :=
  (toValuationSubring O h).valuation_le_one_iff x

theorem smul_eq_coe_mul {R : Subalgebra vk.integer K} (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem valuation_lt_pow_of_mem_span_pow {O R : Subalgebra vk.integer K} (h : IsValuationSubalgebra O) (hRO : R ≤ O) {I : Set K} {f : K} (hf : f ≠ 0)
    (hI : ∀ x ∈ I, (toValuationSubring O h).valuation x < (toValuationSubring O h).valuation f) :
    ∀ j, 1 ≤ j → ∀ c ∈ (Submodule.span R I ^ j : Submodule R K), (toValuationSubring O h).valuation c < (toValuationSubring O h).valuation f ^ j := by
  set v := (toValuationSubring O h).valuation
  have vf : v f ≠ 0 := (Valuation.ne_zero_iff v).2 hf
  let B : ℕ → Submodule R K := fun j =>
    { carrier := {c | v c < v f ^ j}
      add_mem' := fun ha hb => v.map_add_lt ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]; exact zero_lt_iff.2 (pow_ne_zero _ vf)
      smul_mem' := fun r c hc => by
        simp only [Set.mem_ofPred_eq, smul_eq_coe_mul, map_mul] at hc ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((valuation_le_one_iff_mem h).2 (hRO r.2))) hc }
  have hB1 : Submodule.span R I ≤ B 1 := span_le.2 fun x hx => by
    show v x < v f ^ 1
    rw [pow_one]; exact hI x hx
  have hBm : ∀ a b, B a * B b ≤ B (a + b) := fun a b => mul_le.2 fun x hx y hy => by
    show v (x * y) < v f ^ (a + b)
    have hx' : v x < v f ^ a := hx
    have hy' : v y < v f ^ b := hy
    rw [map_mul, pow_add]
    calc v x * v y ≤ v x * v f ^ b := by gcongr
      _ < v f ^ a * v f ^ b := mul_lt_mul_of_pos_right hx' (zero_lt_iff.2 (pow_ne_zero _ vf))
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro c hc; rw [pow_one] at hc; exact hB1 hc
  | succ n hn ih =>
    intro c hc
    rw [pow_succ] at hc
    exact hBm n 1 (mul_le_mul' (fun x hx => ih x hx) hB1 hc)

theorem valuation_lt_of_not_mem_span {O : Subalgebra vk.integer K} (h : IsValuationSubalgebra O) {I : Set K} {f : K} (hn : f ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I) :
    f ≠ 0 ∧ ∀ x ∈ I, (toValuationSubring O h).valuation x < (toValuationSubring O h).valuation f := by
  set v := (toValuationSubring O h).valuation
  have f0 : f ≠ 0 := fun e => hn (e ▸ (Submodule.span O I).zero_mem)
  refine ⟨f0, fun x hx => ?_⟩
  by_contra hle
  push Not at hle
  have vf : v f ≠ 0 := (Valuation.ne_zero_iff v).2 f0
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hle
    exact vf (le_antisymm hle zero_le)
  have vx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 x0
  have hO : f / x ∈ O := (valuation_le_one_iff_mem h).1 (by rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 vx)).2 hle)
  apply hn
  have e : f = (⟨f / x, hO⟩ : O) • x := by rw [smul_eq_coe_mul]; simp [div_mul_cancel₀ _ x0]
  rw [e]; exact (Submodule.span O I).smul_mem _ (subset_span hx)

theorem mem_span_of_mem_integralClosureIdeal {R : Subalgebra vk.integer K} {I : Set K} {f : K} (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) {O : Subalgebra vk.integer K}
    (h : IsValuationSubalgebra O) (hRO : R ≤ O) : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I := by
  by_contra hn
  obtain ⟨f0, hI⟩ := valuation_lt_of_not_mem_span h hn
  set v := (toValuationSubring O h).valuation
  have vf : v f ≠ 0 := (Valuation.ne_zero_iff v).2 f0
  obtain ⟨n, c, hn0, hc, he⟩ := hf
  have hlt : v (f ^ n) < v f ^ n := by
    have e2 : f ^ n = - ∑ i ∈ Finset.range n, c (n - i) * f ^ i := eq_neg_of_add_eq_zero_left he
    rw [e2, Valuation.map_neg]
    refine v.map_sum_lt (pow_ne_zero _ vf) fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hb := valuation_lt_pow_of_mem_span_pow h hRO f0 hI (n - i) (by omega) (c (n - i)) (hc (n - i))
    rw [map_mul, map_pow]
    calc v (c (n - i)) * v f ^ i < v f ^ (n - i) * v f ^ i :=
          mul_lt_mul_of_pos_right hb (zero_lt_iff.2 (pow_ne_zero _ vf))
      _ = v f ^ n := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
