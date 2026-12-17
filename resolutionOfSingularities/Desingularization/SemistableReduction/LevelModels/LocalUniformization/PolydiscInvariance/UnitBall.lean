import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.StableIdealPrincipal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
universe rbu
private theorem Desingularization.SemistableReduction.toFun_algebraMap_valuationInteger_le_one {k K : Type rbu} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (c : vk.integer) : w.v (algebraMap k K (c : k)) ≤ 1 := by
  rcases w.triv with h | h
  · rw [h]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
  · by_cases h0 : (c : k) = 0
    · rw [h0, map_zero]
      have h1 := w.mul 0 w.R.zero_mem 0 w.R.zero_mem
      rw [mul_zero] at h1
      nlinarith [w.nonneg 0]
    · exact (h _ h0).le

noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint vk K) (h : w.R = ⊤)
include h

theorem mem_support (x : K) : x ∈ w.R := by rw [h]; exact Algebra.mem_top

theorem toFun_zero : w.v 0 = 0 := (w.supp 0 (mem_support w h 0)).2 (fun hu => hu.2.1 rfl)

theorem toFun_mul (x y : K) : w.v (x * y) = w.v x * w.v y := w.mul x (mem_support w h x) y (mem_support w h y)

theorem toFun_add_le_max (x y : K) : w.v (x + y) ≤ max (w.v x) (w.v y) := w.add x (mem_support w h x) y (mem_support w h y)

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h1 : w.v (-1) * w.v (-1) = 1 := by rw [← toFun_mul w h, neg_one_mul, neg_neg, w.one]
  have h2 := w.nonneg (-1)
  nlinarith

theorem toFun_neg (x : K) : w.v (-x) = w.v x := by
  rw [neg_eq_neg_one_mul, toFun_mul w h, toFun_neg_one w h, one_mul]

theorem toFun_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ j ∈ s, w.v (f j) ≤ M) :
    w.v (∑ j ∈ s, f j) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero w h, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (toFun_add_le_max w h _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

noncomputable def toMonoidWithZeroHom : K →*₀ ℝ where
  toFun := w.v
  map_zero' := toFun_zero w h
  map_one' := w.one
  map_mul' := toFun_mul w h

theorem toMonoidWithZeroHom_apply (x : K) : toMonoidWithZeroHom w h x = w.v x := rfl

def unitBall : Subalgebra vk.integer K where
  carrier := {x | w.v x ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [toFun_mul w h]; exact mul_le_one₀ ha (w.nonneg b) hb
  add_mem' := fun ha hb => (toFun_add_le_max w h _ _).trans (max_le ha hb)
  algebraMap_mem' := fun c => (Desingularization.SemistableReduction.toFun_algebraMap_valuationInteger_le_one w c)

theorem mem_unitBall_iff {x : K} : x ∈ unitBall w h ↔ w.v x ≤ 1 := Iff.rfl

theorem toFun_le_one_of_isIntegral {A : Subalgebra vk.integer K} (hA : ∀ a ∈ A, w.v a ≤ 1) {x : K} (hx : IsIntegral A x) :
    w.v x ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨p, hpm, hp⟩ := hx
  set n := p.natDegree
  have hn : 0 < n := by
    by_contra h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpm (by omega)
    rw [this, Polynomial.eval₂_one] at hp
    exact one_ne_zero hp
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree, map_one, one_mul] at hp
  have e : x ^ n = -∑ j ∈ Finset.range n, (algebraMap A K) (p.coeff j) * x ^ j := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hp
  have hx1 : 0 ≤ w.v x := w.nonneg x
  have hb : w.v (∑ j ∈ Finset.range n, (algebraMap A K) (p.coeff j) * x ^ j) ≤ w.v x ^ (n - 1) := by
    apply toFun_sum_le_of_forall_le w h _ _ (pow_nonneg hx1 _)
    intro j hj
    rw [Finset.mem_range] at hj
    rw [toFun_mul w h, ← toMonoidWithZeroHom_apply w h (x ^ j), map_pow, toMonoidWithZeroHom_apply]
    have hc : w.v ((algebraMap A K) (p.coeff j)) ≤ 1 := hA _ (p.coeff j).2
    have hp' : w.v x ^ j ≤ w.v x ^ (n - 1) := pow_le_pow_right₀ hlt.le (by omega)
    calc w.v ((algebraMap A K) (p.coeff j)) * w.v x ^ j ≤ 1 * w.v x ^ (n - 1) :=
          mul_le_mul hc hp' (pow_nonneg hx1 _) zero_le_one
      _ = _ := one_mul _
  rw [← toFun_neg w h, ← e, ← toMonoidWithZeroHom_apply w h (x ^ n), map_pow, toMonoidWithZeroHom_apply] at hb
  have : w.v x ^ n = w.v x * w.v x ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this] at hb
  have hpos : 0 < w.v x ^ (n - 1) := pow_pos (by linarith) _
  nlinarith
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
