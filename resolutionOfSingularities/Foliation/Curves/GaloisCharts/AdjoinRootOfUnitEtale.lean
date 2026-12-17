import Mathlib
import Foliation.Curves.GaloisCharts.GaloisChartEtaleStatements

namespace Foliation.Curves.GaloisCharts
open Polynomial

universe u

theorem derivative_identity_X_pow_sub_C {R : Type*} [CommRing R] (m : ℕ) (u : R) (p q : R[X]) (h : X ^ m - C u = p * q) :
    derivative p * (X * q) + p * (X * derivative q - C (m : R) * q) = C ((m : R) * u) := by
  have hd : derivative (X ^ m - C u : R[X]) = derivative (p * q) := by rw [h]
  rw [derivative_mul, derivative_sub, derivative_X_pow, derivative_C, sub_zero] at hd
  have e1 : X * (C (m : R) * X ^ (m - 1)) = C (m : R) * X ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [← mul_assoc, mul_comm X, mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  have e2 : C (m : R) * X ^ m = C (m : R) * (p * q) + C ((m : R) * u) := by
    rw [← h, C_mul]; ring
  have e3 : X * (derivative p * q + p * derivative q) = C (m : R) * (p * q) + C ((m : R) * u) := by
    rw [← hd, e1, e2]
  linear_combination e3

theorem adjoinRootOfUnitStandardEtale : AdjoinRootOfUnitStandardEtale.{u} := by
  intro R S _ _ _ _ _ _ hinj m hm u hu x hx
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hm0 : m ≠ 0 := by
    rintro rfl; simp at hm
  have hxi : IsIntegral R x := ⟨X ^ m - C u, monic_X_pow_sub_C u hm0, by simp [hx]⟩
  have hdvd : minpoly R x ∣ X ^ m - C u := minpoly.isIntegrallyClosed_dvd hxi (by simp [hx])
  obtain ⟨q, hq⟩ := hdvd
  have hid := derivative_identity_X_pow_sub_C m u (minpoly R x) q hq
  obtain ⟨c, hc⟩ := (hm.mul hu).exists_left_inv
  let P : StandardEtalePair R :=
    { f := minpoly R x, monic_f := minpoly.monic hxi, g := 1,
      cond := ⟨C c * (X * q), C c * (X * derivative q - C (m : R) * q), 0, by
        rw [pow_zero]
        calc derivative (minpoly R x) * (C c * (X * q)) + minpoly R x * (C c * (X * derivative q - C (m : R) * q))
            = C c * (derivative (minpoly R x) * (X * q) + minpoly R x * (X * derivative q - C (m : R) * q)) := by ring
          _ = 1 := by rw [hid, ← C_mul, hc, C_1]⟩ }
  have h1 : IsUnit (AdjoinRoot.mk P.f P.g) := by simp [P]
  have : IsLocalization.Away (AdjoinRoot.mk P.f P.g) (AdjoinRoot (minpoly R x)) :=
    IsLocalization.away_of_isUnit_of_bijective _ h1 Function.bijective_id
  let e1 : Localization.Away (AdjoinRoot.mk P.f P.g) ≃ₐ[AdjoinRoot (minpoly R x)] AdjoinRoot (minpoly R x) :=
    IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk P.f P.g)) _ _
  let e : P.Ring ≃ₐ[R] Algebra.adjoin R ({x} : Set S) :=
    (P.equivAwayAdjoinRoot.trans (e1.restrictScalars R)).trans (minpoly.equivAdjoin hxi)
  exact Algebra.IsStandardEtale.of_equiv e

end Foliation.Curves.GaloisCharts
