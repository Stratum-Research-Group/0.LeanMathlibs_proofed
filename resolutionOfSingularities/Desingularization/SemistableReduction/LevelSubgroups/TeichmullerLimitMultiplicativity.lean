import Desingularization.SemistableReduction.LevelSubgroups.TeichmullerLimit
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : TeichmullerLiftHypotheses p P₀ N A z zs φ₁ ε)
include H

theorem TeichmullerLiftHypotheses.mul_eq_sum_digitSum_carry {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') : y * y' = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p,
    basisMonomial z (digitSum (one_lt_of_prime (p := p)) I J) *
      (basisMonomial z (carry (one_lt_of_prime (p := p)) I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p := by
  conv_lhs => rw [(pBasisCoeff_mem_and_eq_sum H.pb hy.1).2, (pBasisCoeff_mem_and_eq_sum H.pb hy'.1).2]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [basisMonomial_eq_boundedMonomial, basisMonomial_eq_boundedMonomial, basisMonomial_eq_boundedMonomial, basisMonomial_eq_boundedMonomial]
  linear_combination (pBasisCoeff p A z y I ^ p * pBasisCoeff p A z y' J ^ p) * boundedMonomial_mul (one_lt_of_prime (p := p)) z I J

theorem TeichmullerLiftHypotheses.coeffsNormLE_liftLimit_mul_sub (n : ℕ) : ∀ y y', InUnitBall A y → InUnitBall A y' →
    CoeffsNormLE (ε ^ (p ^ n)) (liftLimit p A z zs φ₁ (y * y') - liftLimit p A z zs φ₁ y * liftLimit p A z zs φ₁ y') := by
  induction n with
  | zero =>
    intro y y' hy hy'
    rw [pow_zero, pow_one]
    have e : liftLimit p A z zs φ₁ (y * y') - liftLimit p A z zs φ₁ y * liftLimit p A z zs φ₁ y' =
        (liftLimit p A z zs φ₁ (y * y') - φ₁ (y * y')) + (φ₁ (y * y') - φ₁ y * φ₁ y') -
        (liftLimit p A z zs φ₁ y * liftLimit p A z zs φ₁ y' - φ₁ y * φ₁ y') := by ring
    rw [e]
    exact ((H.coeffsNormLE_liftLimit_sub_initial (hy.mul hy')).add (H.isApproxHom.mul y y' hy hy')).sub
      (coeffsNormLE_mul_sub_mul (H.coeffsNormLE_one_liftLimit hy) (H.isApproxHom.bd y' hy') (H.coeffsNormLE_liftLimit_sub_initial hy) (H.coeffsNormLE_liftLimit_sub_initial hy'))
  | succ n ih =>
    intro y y' hy hy'
    have hp := one_lt_of_prime (p := p)
    have hU : ∀ I J, InUnitBall A (basisMonomial z (carry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) := fun I J =>
      (inUnitBall_basisMonomial H.pb _).mul ((H.inUnitBall_pBasisCoeff hy I).mul (H.inUnitBall_pBasisCoeff hy' J))
    have hU2 : ∀ I J, InUnitBall A (basisMonomial z (digitSum hp I J) * (basisMonomial z (carry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p) :=
      fun I J => (inUnitBall_basisMonomial H.pb _).mul ((hU I J).pow p)
    have L : liftLimit p A z zs φ₁ (y * y') = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p, boundedMonomial zs (digitSum hp I J) *
        liftLimit p A z zs φ₁ (basisMonomial z (carry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p := by
      rw [H.mul_eq_sum_digitSum_carry hy hy', H.liftLimit_sum _ _ fun I _ => InUnitBall.sum _ _ fun J _ => hU2 I J]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [H.liftLimit_sum _ _ fun J _ => hU2 I J]
      exact Finset.sum_congr rfl fun J _ => H.liftLimit_basisMonomial_mul_pow _ (hU I J)
    have R : liftLimit p A z zs φ₁ y * liftLimit p A z zs φ₁ y' = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p,
        boundedMonomial zs (digitSum hp I J) *
        (boundedMonomial zs (carry hp I J) * (liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) * liftLimit p A z zs φ₁ (pBasisCoeff p A z y' J))) ^ p := by
      rw [H.liftLimit_eq_sum_pBasisCoeff hy, H.liftLimit_eq_sum_pBasisCoeff hy', Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      linear_combination (liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) ^ p * liftLimit p A z zs φ₁ (pBasisCoeff p A z y' J) ^ p) *
        boundedMonomial_mul hp zs I J
    rw [L, R, ← Finset.sum_sub_distrib]
    refine coeffsNormLE_sum _ _ (pow_nonneg H.h0 _) fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine coeffsNormLE_sum _ _ (pow_nonneg H.h0 _) fun J _ => ?_
    rw [← mul_sub, ← sub_pow_char]
    refine (H.boundedMonomial_mem_and_coeffsNormLE_one _).2.mul_of_one_left ?_
    rw [pow_pow_succ]
    refine CoeffsNormLE.pow ?_ p
    have e : liftLimit p A z zs φ₁ (basisMonomial z (carry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) -
        boundedMonomial zs (carry hp I J) * (liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) * liftLimit p A z zs φ₁ (pBasisCoeff p A z y' J)) =
        (liftLimit p A z zs φ₁ (basisMonomial z (carry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) -
          liftLimit p A z zs φ₁ (basisMonomial z (carry hp I J)) * liftLimit p A z zs φ₁ (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) +
        liftLimit p A z zs φ₁ (basisMonomial z (carry hp I J)) *
          (liftLimit p A z zs φ₁ (pBasisCoeff p A z y I * pBasisCoeff p A z y' J) -
            liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) * liftLimit p A z zs φ₁ (pBasisCoeff p A z y' J)) := by
      rw [H.liftLimit_basisMonomial]; ring
    rw [e]
    exact (ih _ _ (inUnitBall_basisMonomial H.pb _) ((H.inUnitBall_pBasisCoeff hy I).mul (H.inUnitBall_pBasisCoeff hy' J))).add
      ((H.coeffsNormLE_one_liftLimit (inUnitBall_basisMonomial H.pb _)).mul_of_one_left (ih _ _ (H.inUnitBall_pBasisCoeff hy I) (H.inUnitBall_pBasisCoeff hy' J)))

theorem TeichmullerLiftHypotheses.liftLimit_mul {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') :
    liftLimit p A z zs φ₁ (y * y') = liftLimit p A z zs φ₁ y * liftLimit p A z zs φ₁ y' :=
  sub_eq_zero.1 (eq_zero_of_forall_coeffsNormLE H.h0 H.h1 (one_lt_of_prime (p := p)) fun n => H.coeffsNormLE_liftLimit_mul_sub n y y' hy hy')

theorem TeichmullerLiftHypotheses.coeff_zero_boundedMonomial (I : Fin s → Fin p) : PowerSeries.coeff 0 (boundedMonomial zs I) = basisMonomial z I := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, boundedMonomial, basisMonomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, (H.zs i).2.1]

theorem TeichmullerLiftHypotheses.norm_coeff_zero_liftLimit_sub_le (n : ℕ) : ∀ y, InUnitBall A y →
    ‖PowerSeries.coeff 0 (liftLimit p A z zs φ₁ y) - y‖ ≤ ε ^ (p ^ n) := by
  induction n with
  | zero =>
    intro y hy
    rw [pow_zero, pow_one]
    have e : PowerSeries.coeff 0 (liftLimit p A z zs φ₁ y) - y =
        PowerSeries.coeff 0 (liftLimit p A z zs φ₁ y - φ₁ y) + (PowerSeries.coeff 0 (φ₁ y) - y) := by
      rw [map_sub]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (H.coeffsNormLE_liftLimit_sub_initial hy 0) (H.a y hy.1 hy.2).2)
  | succ n ih =>
    intro y hy
    have key : PowerSeries.coeff 0 (∑ I, boundedMonomial zs I * liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) ^ p) -
        ∑ I, basisMonomial z I * pBasisCoeff p A z y I ^ p =
        ∑ I, basisMonomial z I * (PowerSeries.coeff 0 (liftLimit p A z zs φ₁ (pBasisCoeff p A z y I)) - pBasisCoeff p A z y I) ^ p := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
      simp_rw [map_mul, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, H.coeff_zero_boundedMonomial, sub_pow_char, mul_sub,
        Finset.sum_sub_distrib]
    rw [← (pBasisCoeff_mem_and_eq_sum H.pb hy.1).2] at key
    rw [H.liftLimit_eq_sum_pBasisCoeff hy, key]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg H.h0 _) fun I _ => ?_
    rw [norm_mul, norm_pow, pow_pow_succ]
    exact (mul_le_mul (inUnitBall_basisMonomial H.pb I).2 (pow_le_pow_left₀ (norm_nonneg _) (ih _ (H.inUnitBall_pBasisCoeff hy I)) p)
      (pow_nonneg (norm_nonneg _) _) zero_le_one).trans (le_of_eq (one_mul _))

theorem TeichmullerLiftHypotheses.coeff_zero_liftLimit {y : P} (hy : InUnitBall A y) : PowerSeries.coeff 0 (liftLimit p A z zs φ₁ y) = y :=
  sub_eq_zero.1 (eq_zero_of_forall_norm_le H.h0 H.h1 (one_lt_of_prime (p := p)) fun n => H.norm_coeff_zero_liftLimit_sub_le n y hy)

end

end Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
