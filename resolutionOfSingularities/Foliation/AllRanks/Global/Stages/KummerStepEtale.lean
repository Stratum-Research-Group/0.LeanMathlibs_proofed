import Foliation.AllRanks.Global.Stages.StageDatumRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages.KummerStep

open Polynomial

variable {M : Type v} [CommRing M]

theorem etale_comp_of_etale_away {M0 : Type v} [CommRing M0] (σ0 : M0 →+* M) (g0 : M)
    (het : RingHom.Etale ((algebraMap M (Localization.Away g0)).comp σ0))
    (T : Type v) [CommRing T] [Algebra M T] [Algebra.Etale M T]
    (B : Type v) [CommRing B] [Algebra T B] [IsLocalization.Away (algebraMap M T g0) B] :
    RingHom.Etale ((algebraMap T B).comp ((algebraMap M T).comp σ0)) := by
  letI : Algebra M B := ((algebraMap T B).comp (algebraMap M T)).toAlgebra
  have : IsScalarTower M T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let A := Localization.Away g0
  have hunit : IsUnit (algebraMap M B g0) :=
    IsLocalization.Away.algebraMap_isUnit (S := B) (algebraMap M T g0)
  let φ : A →+* B := IsLocalization.Away.lift g0 hunit
  letI : Algebra A B := φ.toAlgebra
  have : IsScalarTower M A B := IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap M B x = φ (algebraMap M A x)
    rw [IsLocalization.Away.lift_eq])
  have : IsLocalization (Algebra.algebraMapSubmonoid T (Submonoid.powers g0)) B := by
    have e : Algebra.algebraMapSubmonoid T (Submonoid.powers g0) =
        Submonoid.powers (algebraMap M T g0) := Submonoid.map_powers _ _
    rw [e]; infer_instance
  have : Algebra.IsPushout M T A B :=
    (Algebra.isLocalization_iff_isPushout (R := M) (S := Submonoid.powers g0) (A := A)).mp inferInstance
  have h1 : (algebraMap A B).Etale :=
    RingHom.Etale.isStableUnderBaseChange M T A B (RingHom.etale_algebraMap.mpr inferInstance)
  have hc := RingHom.Etale.stableUnderComposition _ _ het h1
  have he : (algebraMap A B).comp ((algebraMap M A).comp σ0) =
      (algebraMap T B).comp ((algebraMap M T).comp σ0) := by
    ext x
    show φ (algebraMap M A (σ0 x)) = _
    rw [IsLocalization.Away.lift_eq]; rfl
  rw [← he]; exact hc

theorem etale_adjoinRoot_away (n : ℕ) (hn : 1 ≤ n) (F : M) (g : M[X])
    (hg : ∃ p₁ p₂ k, derivative (X ^ n - C F) * p₁ + (X ^ n - C F) * p₂ = g ^ k) :
    Algebra.Etale M (Localization.Away (AdjoinRoot.mk (X ^ n - C F) g)) := by
  let P : StandardEtalePair M := ⟨X ^ n - C F, monic_X_pow_sub_C F (by omega), g, hg⟩
  exact Algebra.Etale.of_equiv P.equivAwayAdjoinRoot

lemma derivative_X_pow_sub_C_mul (n : ℕ) (hn : 1 ≤ n) (hu : IsUnit (n : M)) (F : M) :
    derivative (X ^ n - C F) * (C (↑hu.unit⁻¹ : M) * X) = X ^ n := by
  rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
  have h1 : (C (n : M) : M[X]) * C (↑hu.unit⁻¹ : M) = 1 := by
    rw [← C_mul, IsUnit.mul_val_inv, C_1]
  have h2 : (X : M[X]) ^ (n - 1) * X = X ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  calc C (n : M) * X ^ (n - 1) * (C (↑hu.unit⁻¹ : M) * X)
      = (C (n : M) * C (↑hu.unit⁻¹ : M)) * (X ^ (n - 1) * X) := by ring
    _ = X ^ n := by rw [h1, h2, one_mul]

theorem etale_away_root_X_pow_sub_C (n : ℕ) (hn : 1 ≤ n) (hu : IsUnit (n : M)) (F : M) :
    Algebra.Etale M (Localization.Away (AdjoinRoot.root (X ^ n - C F))) :=
  etale_adjoinRoot_away n hn F X ⟨C (↑hu.unit⁻¹ : M) * X, 0, n, by
    rw [mul_zero, add_zero]; exact derivative_X_pow_sub_C_mul n hn hu F⟩

theorem etale_adjoinRoot_X_pow_sub_one (n : ℕ) (hn : 1 ≤ n) (hu : IsUnit (n : M)) :
    Algebra.Etale M (AdjoinRoot (X ^ n - C (1 : M))) := by
  haveI := etale_adjoinRoot_away n hn (1 : M) 1 ⟨C (↑hu.unit⁻¹ : M) * X, -1, 0, by
    rw [derivative_X_pow_sub_C_mul n hn hu 1, pow_zero, C_1]; ring⟩
  have hu1 : IsUnit (AdjoinRoot.mk (X ^ n - C (1 : M)) 1) := by rw [_root_.map_one]; exact isUnit_one
  exact Algebra.Etale.of_equiv
    ((IsLocalization.atUnit (AdjoinRoot (X ^ n - C (1 : M)))
      (Localization.Away (AdjoinRoot.mk (X ^ n - C (1 : M)) 1)) _ hu1).symm.restrictScalars M)

end Foliation.AllRanks.Global.Stages.KummerStep
