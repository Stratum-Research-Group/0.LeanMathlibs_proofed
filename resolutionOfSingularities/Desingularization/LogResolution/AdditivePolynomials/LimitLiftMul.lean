import Desingularization.LogResolution.AdditivePolynomials.LimitLift
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : IsApproxLift p P₀ N A z zs φ₁ ε)
include H

theorem IsApproxLift.mul_eq_sum_addDigit_addCarry {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') : y * y' = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p,
    evalMonomial z (addDigit (one_lt_prime (p := p)) I J) *
      (evalMonomial z (addCarry (one_lt_prime (p := p)) I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p := by
  conv_lhs => rw [(pBasisCoeff_mem_and_eq_sum H.pb hy.1).2, (pBasisCoeff_mem_and_eq_sum H.pb hy'.1).2]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [evalMonomial_eq_digitMonomial, evalMonomial_eq_digitMonomial, evalMonomial_eq_digitMonomial, evalMonomial_eq_digitMonomial]
  linear_combination (pBasisCoeff p A z y I ^ p * pBasisCoeff p A z y' J ^ p) * digitMonomial_mul (one_lt_prime (p := p)) z I J

theorem IsApproxLift.coeffNormLe_limitLift_mul_sub (n : ℕ) : ∀ y y', InUnitBall A y → InUnitBall A y' →
    CoeffNormLe (ε ^ (p ^ n)) (limitLift p A z zs φ₁ (y * y') - limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y') := by
  induction n with
  | zero =>
    intro y y' hy hy'
    rw [pow_zero, pow_one]
    have e : limitLift p A z zs φ₁ (y * y') - limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y' =
        (limitLift p A z zs φ₁ (y * y') - φ₁ (y * y')) + (φ₁ (y * y') - φ₁ y * φ₁ y') -
        (limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y' - φ₁ y * φ₁ y') := by ring
    rw [e]
    exact ((H.coeffNormLe_limitLift_sub_initialLift (hy.mul hy')).add (H.isApproxHom.mul y y' hy hy')).sub
      (coeffNormLe_mul_sub (H.coeffNormLe_one_limitLift hy) (H.isApproxHom.bd y' hy') (H.coeffNormLe_limitLift_sub_initialLift hy) (H.coeffNormLe_limitLift_sub_initialLift hy'))
  | succ n ih =>
    intro y y' hy hy'
    have hp := one_lt_prime (p := p)
    have hU : ∀ I J, InUnitBall A (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) := fun I J =>
      (inUnitBall_evalMonomial H.pb _).mul ((H.inUnitBall_pBasisCoeff hy I).mul (H.inUnitBall_pBasisCoeff hy' J))
    have hU2 : ∀ I J, InUnitBall A (evalMonomial z (addDigit hp I J) * (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p) :=
      fun I J => (inUnitBall_evalMonomial H.pb _).mul ((hU I J).pow p)
    have L : limitLift p A z zs φ₁ (y * y') = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p, digitMonomial zs (addDigit hp I J) *
        limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p := by
      rw [H.mul_eq_sum_addDigit_addCarry hy hy', H.limitLift_sum _ _ fun I _ => InUnitBall.sum _ _ fun J _ => hU2 I J]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [H.limitLift_sum _ _ fun J _ => hU2 I J]
      exact Finset.sum_congr rfl fun J _ => H.limitLift_evalMonomial_mul_pow _ (hU I J)
    have R : limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y' = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p,
        digitMonomial zs (addDigit hp I J) *
        (digitMonomial zs (addCarry hp I J) * (limitLift p A z zs φ₁ (pBasisCoeff p A z y I) * limitLift p A z zs φ₁ (pBasisCoeff p A z y' J))) ^ p := by
      rw [H.limitLift_eq_sum_digitMonomial_mul_pow hy, H.limitLift_eq_sum_digitMonomial_mul_pow hy', Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      linear_combination (limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p * limitLift p A z zs φ₁ (pBasisCoeff p A z y' J) ^ p) *
        digitMonomial_mul hp zs I J
    rw [L, R, ← Finset.sum_sub_distrib]
    refine coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun J _ => ?_
    rw [← mul_sub, ← sub_pow_char]
    refine (H.digitMonomial_mem_and_coeffNormLe_one _).2.one_mul ?_
    rw [pow_pow_succ]
    refine CoeffNormLe.pow ?_ p
    have e : limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) -
        digitMonomial zs (addCarry hp I J) * (limitLift p A z zs φ₁ (pBasisCoeff p A z y I) * limitLift p A z zs φ₁ (pBasisCoeff p A z y' J)) =
        (limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) -
          limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J)) * limitLift p A z zs φ₁ (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) +
        limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J)) *
          (limitLift p A z zs φ₁ (pBasisCoeff p A z y I * pBasisCoeff p A z y' J) -
            limitLift p A z zs φ₁ (pBasisCoeff p A z y I) * limitLift p A z zs φ₁ (pBasisCoeff p A z y' J)) := by
      rw [H.limitLift_evalMonomial]; ring
    rw [e]
    exact (ih _ _ (inUnitBall_evalMonomial H.pb _) ((H.inUnitBall_pBasisCoeff hy I).mul (H.inUnitBall_pBasisCoeff hy' J))).add
      ((H.coeffNormLe_one_limitLift (inUnitBall_evalMonomial H.pb _)).one_mul (ih _ _ (H.inUnitBall_pBasisCoeff hy I) (H.inUnitBall_pBasisCoeff hy' J)))

theorem IsApproxLift.limitLift_mul {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') :
    limitLift p A z zs φ₁ (y * y') = limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y' :=
  sub_eq_zero.1 (eq_zero_of_coeffNormLe_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => H.coeffNormLe_limitLift_mul_sub n y y' hy hy')

theorem IsApproxLift.coeff_zero_digitMonomial (I : Fin s → Fin p) : PowerSeries.coeff 0 (digitMonomial zs I) = evalMonomial z I := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, digitMonomial, evalMonomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, (H.zs i).2.1]

theorem IsApproxLift.norm_coeff_zero_limitLift_sub_le (n : ℕ) : ∀ y, InUnitBall A y →
    ‖PowerSeries.coeff 0 (limitLift p A z zs φ₁ y) - y‖ ≤ ε ^ (p ^ n) := by
  induction n with
  | zero =>
    intro y hy
    rw [pow_zero, pow_one]
    have e : PowerSeries.coeff 0 (limitLift p A z zs φ₁ y) - y =
        PowerSeries.coeff 0 (limitLift p A z zs φ₁ y - φ₁ y) + (PowerSeries.coeff 0 (φ₁ y) - y) := by
      rw [map_sub]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (H.coeffNormLe_limitLift_sub_initialLift hy 0) (H.a y hy.1 hy.2).2)
  | succ n ih =>
    intro y hy
    have key : PowerSeries.coeff 0 (∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p) -
        ∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p =
        ∑ I, evalMonomial z I * (PowerSeries.coeff 0 (limitLift p A z zs φ₁ (pBasisCoeff p A z y I)) - pBasisCoeff p A z y I) ^ p := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
      simp_rw [map_mul, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, H.coeff_zero_digitMonomial, sub_pow_char, mul_sub,
        Finset.sum_sub_distrib]
    rw [← (pBasisCoeff_mem_and_eq_sum H.pb hy.1).2] at key
    rw [H.limitLift_eq_sum_digitMonomial_mul_pow hy, key]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg H.h0 _) fun I _ => ?_
    rw [norm_mul, norm_pow, pow_pow_succ]
    exact (mul_le_mul (inUnitBall_evalMonomial H.pb I).2 (pow_le_pow_left₀ (norm_nonneg _) (ih _ (H.inUnitBall_pBasisCoeff hy I)) p)
      (pow_nonneg (norm_nonneg _) _) zero_le_one).trans (le_of_eq (one_mul _))

theorem IsApproxLift.coeff_zero_limitLift {y : P} (hy : InUnitBall A y) : PowerSeries.coeff 0 (limitLift p A z zs φ₁ y) = y :=
  sub_eq_zero.1 (eq_zero_of_norm_le_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => H.norm_coeff_zero_limitLift_sub_le n y hy)

end

end Desingularization.LogResolution.AnalyticFrames.PBasisDigits
