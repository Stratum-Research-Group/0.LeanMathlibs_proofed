import Mathlib
import Desingularization.FunctorialResolution.LaurentDescent.ExtendedPrime
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.LaurentDescent

open AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

abbrev MultiLaurent (R : Type*) [CommRing R] (n : ℕ) := AddMonoidAlgebra R (Fin n →₀ ℤ)

theorem algebraMap_multiLaurent_single {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n : ℕ}
    (m : Fin n →₀ ℤ) (a : R) :
    algebraMap (MultiLaurent R n) (MultiLaurent T n) (single m a) = single m (algebraMap R T a) := by
  simp

theorem coeff_algebraMap_multiLaurent {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n : ℕ}
    (x : MultiLaurent R n) (m : Fin n →₀ ℤ) : (algebraMap (MultiLaurent R n) (MultiLaurent T n) x).coeff m = algebraMap R T (x.coeff m) := by
  simp

theorem algebraMap_multiLaurent_eq_single {R : Type*} [CommRing R] {n : ℕ} (a : R) :
    algebraMap R (MultiLaurent R n) a = single 0 a := by
  rfl

theorem eq_sum_single {R : Type*} [CommRing R] {n : ℕ} (x : MultiLaurent R n) :
    x = x.coeff.sum (fun m r => single m r) := by
  exact (sum_coeff_single x).symm

variable {A : Type u} [CommRing A] (n : ℕ) (j : A)

theorem isLocalization_away_multiLaurent : IsLocalization.Away (algebraMap A (MultiLaurent A n) j) (MultiLaurent (Localization.Away j) n) := by
  have h1 : Algebra.IsPushout A A (Localization.Away j) (Localization.Away j) :=
    (Algebra.IsPushout.of_bijective_left (R := A) (A := A) (T := Localization.Away j)
      (by rw [Algebra.algebraMap_self]; exact Function.bijective_id)).symm
  have h2 : Algebra.IsPushout A (MultiLaurent A n) (Localization.Away j)
      (MultiLaurent (Localization.Away j) n) := inferInstance
  have h3 := (Algebra.isLocalization_iff_isPushout (Submonoid.powers j)
    (A := Localization.Away j)).mpr h2
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at h3
  exact h3

noncomputable def awayMultiLaurentEquiv : Localization.Away (algebraMap A (MultiLaurent A n) j) ≃ₐ[MultiLaurent A n] MultiLaurent (Localization.Away j) n :=
  haveI := isLocalization_away_multiLaurent n j
  IsLocalization.algEquiv (Submonoid.powers (algebraMap A (MultiLaurent A n) j)) _ _

theorem awayMultiLaurentEquiv_algebraMap (s : MultiLaurent A n) :
    awayMultiLaurentEquiv n j (algebraMap (MultiLaurent A n) (Localization.Away (algebraMap A (MultiLaurent A n) j)) s) =
      algebraMap (MultiLaurent A n) (MultiLaurent (Localization.Away j) n) s := by
  exact (awayMultiLaurentEquiv n j).commutes s

theorem awayMultiLaurentEquiv_invSelf : awayMultiLaurentEquiv n j (IsLocalization.Away.invSelf (algebraMap A (MultiLaurent A n) j)) =
    single 0 (IsLocalization.Away.invSelf j) := by
  haveI := isLocalization_away_multiLaurent n j
  rw [IsLocalization.Away.invSelf, awayMultiLaurentEquiv, IsLocalization.algEquiv_mk',
    IsLocalization.mk'_eq_iff_eq_mul, map_one]
  change (1 : MultiLaurent (Localization.Away j) n) =
    single 0 (IsLocalization.Away.invSelf j) * algebraMap (MultiLaurent A n) _ (single 0 j)
  rw [algebraMap_multiLaurent_single, single_mul_single, add_zero, mul_comm,
    IsLocalization.Away.mul_invSelf]
  rfl

end Desingularization.FunctorialResolution.LaurentDescent
