import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftLinearity
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : Hypotheses p P₀ N A z zs φ₁ ε)
include H

theorem Hypotheses.lift_prod {y y' : P} (hy : unitSubgroup A y) (hy' : unitSubgroup A y') : y * y' = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p,
    monomial z (charField (one_lt_p (p := p)) I J) *
      (monomial z (charExtension (one_lt_p (p := p)) I J) * (constantPart p A z y I * constantPart p A z y' J)) ^ p := by
  conv_lhs => rw [(componentProj_spec H.pb hy.1).2, (componentProj_spec H.pb hy'.1).2]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [monomial_eq, monomial_eq, monomial_eq, monomial_eq]
  linear_combination (constantPart p A z y I ^ p * constantPart p A z y' J ^ p) * monomialRing_mul (one_lt_p (p := p)) z I J

theorem Hypotheses.lift_mul_sub_mul (n : ℕ) : ∀ y y', unitSubgroup A y → unitSubgroup A y' →
    bound (ε ^ (p ^ n)) (linearMap p A z zs φ₁ (y * y') - linearMap p A z zs φ₁ y * linearMap p A z zs φ₁ y') := by
  induction n with
  | zero =>
    intro y y' hy hy'
    rw [pow_zero, pow_one]
    have e : linearMap p A z zs φ₁ (y * y') - linearMap p A z zs φ₁ y * linearMap p A z zs φ₁ y' =
        (linearMap p A z zs φ₁ (y * y') - φ₁ (y * y')) + (φ₁ (y * y') - φ₁ y * φ₁ y') -
        (linearMap p A z zs φ₁ y * linearMap p A z zs φ₁ y' - φ₁ y * φ₁ y') := by ring
    rw [e]
    exact ((H.norm_lift_le_of_near_zero (hy.mul hy')).add (H.analytic.mul y y' hy hy')).sub
      (isBounded_mul_sub (H.norm_lift_le hy) (H.analytic.bd y' hy') (H.norm_lift_le_of_near_zero hy) (H.norm_lift_le_of_near_zero hy'))
  | succ n ih =>
    intro y y' hy hy'
    have hp := one_lt_p (p := p)
    have hU : ∀ I J, unitSubgroup A (monomial z (charExtension hp I J) * (constantPart p A z y I * constantPart p A z y' J)) := fun I J =>
      (monomial_mem H.pb _).mul ((H.componentProj_mem hy I).mul (H.componentProj_mem hy' J))
    have hU2 : ∀ I J, unitSubgroup A (monomial z (charField hp I J) * (monomial z (charExtension hp I J) * (constantPart p A z y I * constantPart p A z y' J)) ^ p) :=
      fun I J => (monomial_mem H.pb _).mul ((hU I J).pow p)
    have L : linearMap p A z zs φ₁ (y * y') = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p, monomialMap zs (charField hp I J) *
        linearMap p A z zs φ₁ (monomial z (charExtension hp I J) * (constantPart p A z y I * constantPart p A z y' J)) ^ p := by
      rw [H.lift_prod hy hy', H.lift_sum _ _ fun I _ => unitSubgroup.sum _ _ fun J _ => hU2 I J]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [H.lift_sum _ _ fun J _ => hU2 I J]
      exact Finset.sum_congr rfl fun J _ => H.lift_single _ (hU I J)
    have R : linearMap p A z zs φ₁ y * linearMap p A z zs φ₁ y' = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p,
        monomialMap zs (charField hp I J) *
        (monomialMap zs (charExtension hp I J) * (linearMap p A z zs φ₁ (constantPart p A z y I) * linearMap p A z zs φ₁ (constantPart p A z y' J))) ^ p := by
      rw [H.isInvariant hy, H.isInvariant hy', Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      linear_combination (linearMap p A z zs φ₁ (constantPart p A z y I) ^ p * linearMap p A z zs φ₁ (constantPart p A z y' J) ^ p) *
        monomialRing_mul hp zs I J
    rw [L, R, ← Finset.sum_sub_distrib]
    refine isBounded_sum _ _ (pow_nonneg H.h0 _) fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine isBounded_sum _ _ (pow_nonneg H.h0 _) fun J _ => ?_
    rw [← mul_sub, ← sub_pow_char]
    refine (H.monomial_mul_monomial _).2.mul_of_norm_le_one ?_
    rw [boundPow_succ]
    refine bound.pow ?_ p
    have e : linearMap p A z zs φ₁ (monomial z (charExtension hp I J) * (constantPart p A z y I * constantPart p A z y' J)) -
        monomialMap zs (charExtension hp I J) * (linearMap p A z zs φ₁ (constantPart p A z y I) * linearMap p A z zs φ₁ (constantPart p A z y' J)) =
        (linearMap p A z zs φ₁ (monomial z (charExtension hp I J) * (constantPart p A z y I * constantPart p A z y' J)) -
          linearMap p A z zs φ₁ (monomial z (charExtension hp I J)) * linearMap p A z zs φ₁ (constantPart p A z y I * constantPart p A z y' J)) +
        linearMap p A z zs φ₁ (monomial z (charExtension hp I J)) * (linearMap p A z zs φ₁ (constantPart p A z y I * constantPart p A z y' J) -
          linearMap p A z zs φ₁ (constantPart p A z y I) * linearMap p A z zs φ₁ (constantPart p A z y' J)) := by
      rw [H.lift_monomial]; ring
    rw [e]
    exact (ih _ _ (monomial_mem H.pb _) ((H.componentProj_mem hy I).mul (H.componentProj_mem hy' J))).add
      ((H.norm_lift_le (monomial_mem H.pb _)).mul_of_norm_le_one (ih _ _ (H.componentProj_mem hy I) (H.componentProj_mem hy' J)))

theorem Hypotheses.lift_mul {y y' : P} (hy : unitSubgroup A y) (hy' : unitSubgroup A y') :
    linearMap p A z zs φ₁ (y * y') = linearMap p A z zs φ₁ y * linearMap p A z zs φ₁ y' :=
  sub_eq_zero.1 (eq_zero_of_isBounded H.h0 H.h1 (one_lt_p (p := p)) fun n => H.lift_mul_sub_mul n y y' hy hy')

theorem Hypotheses.monomial_C (I : Fin s → Fin p) : PowerSeries.coeff 0 (monomialMap zs I) = monomial z I := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, monomialMap, monomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, (H.zs i).2.1]

theorem Hypotheses.lift_constantCoeff_sub (n : ℕ) : ∀ y, unitSubgroup A y →
    ‖PowerSeries.coeff 0 (linearMap p A z zs φ₁ y) - y‖ ≤ ε ^ (p ^ n) := by
  induction n with
  | zero =>
    intro y hy
    rw [pow_zero, pow_one]
    have e : PowerSeries.coeff 0 (linearMap p A z zs φ₁ y) - y =
        PowerSeries.coeff 0 (linearMap p A z zs φ₁ y - φ₁ y) + (PowerSeries.coeff 0 (φ₁ y) - y) := by
      rw [map_sub]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (H.norm_lift_le_of_near_zero hy 0) (H.a y hy.1 hy.2).2)
  | succ n ih =>
    intro y hy
    have key : PowerSeries.coeff 0 (∑ I, monomialMap zs I * linearMap p A z zs φ₁ (constantPart p A z y I) ^ p) -
        ∑ I, monomial z I * constantPart p A z y I ^ p =
        ∑ I, monomial z I * (PowerSeries.coeff 0 (linearMap p A z zs φ₁ (constantPart p A z y I)) - constantPart p A z y I) ^ p := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
      simp_rw [map_mul, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, H.monomial_C, sub_pow_char, mul_sub,
        Finset.sum_sub_distrib]
    rw [← (componentProj_spec H.pb hy.1).2] at key
    rw [H.isInvariant hy, key]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg H.h0 _) fun I _ => ?_
    rw [norm_mul, norm_pow, boundPow_succ]
    exact (mul_le_mul (monomial_mem H.pb I).2 (pow_le_pow_left₀ (norm_nonneg _) (ih _ (H.componentProj_mem hy I)) p)
      (pow_nonneg (norm_nonneg _) _) zero_le_one).trans (le_of_eq (one_mul _))

theorem Hypotheses.lift_constantCoeff {y : P} (hy : unitSubgroup A y) : PowerSeries.coeff 0 (linearMap p A z zs φ₁ y) = y :=
  sub_eq_zero.1 (eq_of_norm_le H.h0 H.h1 (one_lt_p (p := p)) fun n => H.lift_constantCoeff_sub n y hy)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
