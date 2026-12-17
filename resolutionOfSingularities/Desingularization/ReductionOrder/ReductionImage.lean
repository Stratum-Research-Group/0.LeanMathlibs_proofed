import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.ReductionOrder.AlgebraicIndependentReduction

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.Reduction

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem exists_eq_div_of_mem_sup_closure (Ks : Subfield Q) (Lr : Subring Q) (x : Q)
    (hx : x ∈ Ks ⊔ Subfield.closure (Lr : Set Q)) :
    ∃ a ∈ Subring.closure ((Ks : Set Q) ∪ Lr), ∃ b ∈ Subring.closure ((Ks : Set Q) ∪ Lr),
      b ≠ 0 ∧ x = a / b := by
  have e : Ks ⊔ Subfield.closure (Lr : Set Q) = Subfield.closure ((Ks : Set Q) ∪ Lr) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  rw [e, Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  by_cases hz0 : z = 0
  · exact ⟨0, Subring.zero_mem _, 1, Subring.one_mem _, one_ne_zero, by simp [hz0]⟩
  · exact ⟨y, hy, z, hz, hz0, rfl⟩

theorem exists_ne_zero_mul_mem_of_forall_eq_div (rg : Subring Q) (E : Set Q)
    (hE : ∀ x ∈ E, ∃ a ∈ rg, ∃ b ∈ rg, b ≠ 0 ∧ x = a / b) (s : Finset ℕ) (f : ℕ → Q)
    (hf : ∀ n ∈ s, f n ∈ E) : ∃ D ∈ rg, D ≠ 0 ∧ ∀ n ∈ s, D * f n ∈ rg := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, rg.one_mem, one_ne_zero, by simp⟩
  | insert m s hm ih =>
    obtain ⟨D, hD, hD0, hDs⟩ := ih (fun n hn => hf n (Finset.mem_insert_of_mem hn))
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hE _ (hf m (Finset.mem_insert_self m s))
    refine ⟨D * b, rg.mul_mem hD hb, mul_ne_zero hD0 hb0, ?_⟩
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · rw [hab, show D * b * (a / b) = D * a by field_simp]
      exact rg.mul_mem hD ha
    · rw [show D * b * f n = b * (D * f n) by ring]
      exact rg.mul_mem hb (hDs n hn)

variable {σ : Type*} {N : Subfield Q} (R : N →+* MvPowerSeries σ Q)

theorem hasIntegralCoeffs_apply_of_norm_le_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖) (a : N) (ha : ‖(a : Q)‖ ≤ 1) :
    HasIntegralCoeffs (R a) := fun I => (hR1 a I).trans ha

theorem reduction_apply_ne_zero_of_norm_eq_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖)
    (hR2 : ∀ a, constantCoeff (R a) = a) (a : N) (ha : ‖(a : Q)‖ = 1) : reduction (R a) ≠ 0 := by
  rw [reduction_ne_zero_iff (hasIntegralCoeffs_apply_of_norm_le_one R hR1 a ha.le)]
  refine ⟨0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, hR2, ha]

theorem reduction_apply_eq_zero_of_norm_lt_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖) (a : N) (ha : ‖(a : Q)‖ < 1) :
    reduction (R a) = 0 :=
  (reduction_eq_zero_iff (hasIntegralCoeffs_apply_of_norm_le_one R hR1 a ha.le)).2 fun I => (hR1 a I).trans_lt ha

def reductionImage (rg : Subring Q) : Set (MvPowerSeries σ (residueField Q)) :=
  {w | ∃ a : N, (a : Q) ∈ rg ∧ ‖(a : Q)‖ ≤ 1 ∧ reduction (R a) = w}

theorem isAlgebraic_reduction_of_norm_polynomial_lt_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖)
    (hR2 : ∀ a, constantCoeff (R a) = a) (rg : Subring Q) (hrg : rg ≤ N.toSubring)
    (d : ℕ) (q : ℕ → Q) (hq : ∀ n, q n ∈ rg ∧ ‖q n‖ ≤ 1) (n₀ : ℕ) (hn₀ : n₀ ≤ d) (hq1 : ‖q n₀‖ = 1)
    (e : N) (he : ‖(e : Q)‖ ≤ 1) (hs : ‖∑ n ∈ Finset.range (d + 1), q n * (e : Q) ^ n‖ < 1) :
    IsAlgebraic (Algebra.adjoin (residueField Q) (reductionImage R rg)) (reduction (R e)) := by
  classical
  set S := Algebra.adjoin (residueField Q) (reductionImage R rg) with hS
  let qN : ℕ → N := fun n => ⟨q n, hrg (hq n).1⟩
  have hmem : ∀ n, reduction (R (qN n)) ∈ S := fun n =>
    Algebra.subset_adjoin ⟨qN n, (hq n).1, (hq n).2, rfl⟩
  let P : Polynomial S := ∑ n ∈ Finset.range (d + 1), Polynomial.monomial n ⟨_, hmem n⟩
  refine ⟨P, ?_, ?_⟩
  · intro h
    have := congrArg (fun P => Polynomial.coeff P n₀) h
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single n₀ (fun b _ hb => if_neg hb)
      (fun h' => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn₀)) h'), if_pos rfl] at this
    exact reduction_apply_ne_zero_of_norm_eq_one R hR1 hR2 (qN n₀) hq1 (congrArg Subtype.val this)
  · have hint : ∀ n ∈ Finset.range (d + 1), HasIntegralCoeffs (R (qN n) * R e ^ n) := fun n _ =>
      hasIntegralCoeffs_mul (hasIntegralCoeffs_apply_of_norm_le_one R hR1 _ (hq n).2) (hasIntegralCoeffs_pow_and_reduction_pow _ (hasIntegralCoeffs_apply_of_norm_le_one R hR1 e he) n).1
    have key := (hasIntegralCoeffs_sum_and_reduction_sum (Finset.range (d + 1)) (fun n => R (qN n) * R e ^ n) hint).2
    have hz : reduction (R (∑ n ∈ Finset.range (d + 1), qN n * e ^ n)) = 0 := by
      apply reduction_apply_eq_zero_of_norm_lt_one R hR1
      simpa [qN] using hs
    rw [map_sum] at hz
    simp_rw [map_mul, map_pow] at hz
    rw [key] at hz
    rw [← hz, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.aeval_monomial, reduction_mul (hasIntegralCoeffs_apply_of_norm_le_one R hR1 _ (hq n).2)
      (hasIntegralCoeffs_pow_and_reduction_pow _ (hasIntegralCoeffs_apply_of_norm_le_one R hR1 e he) n).1, (hasIntegralCoeffs_pow_and_reduction_pow _ (hasIntegralCoeffs_apply_of_norm_le_one R hR1 e he) n).2]
    rfl

end Desingularization.NilpotentDerivations.Reduction
