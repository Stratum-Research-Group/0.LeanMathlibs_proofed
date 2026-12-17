import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RingHom.Smooth
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentShear
open LaurentPolynomial

universe u

section

variable {A : Type u} [CommRing A]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit : (LaurentPolynomial A)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit_zpow (n : ℤ) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit (A := A)) ^ n).val = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, T_add]; rfl
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, T_sub]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.eval₂_tUnit_C_mul_T {B : Type u} [CommRing B] (g : A →+* LaurentPolynomial B) (a : A) (n : ℤ) :
    eval₂ g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit (A := B)) (C a * T n) = g a * T n := by
  rw [eval₂_C_mul_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurent_sum_C_mul_T (P : LaurentPolynomial A) : P.coeff.sum (fun l a => C a * T l) = P := by
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  exact Finsupp.sum_congr fun l _ => (single_eq_C_mul_T _ _).symm

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear (ρ : A →+* LaurentPolynomial A) : LaurentPolynomial A →+* LaurentPolynomial A :=
  eval₂ ρ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear (ρ : A →+* LaurentPolynomial A) : LaurentPolynomial A →+* LaurentPolynomial A :=
  eval₂ ((invert : LaurentPolynomial A ≃ₐ[A] LaurentPolynomial A).toRingEquiv.toRingHom.comp ρ) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit

section
variable (ρ : A →+* LaurentPolynomial A)
  (hc : ∀ f : A, (ρ f).coeff.sum (fun _ a => a) = f)
  (ha : ∀ (f : A) (l : ℤ), ρ ((ρ f).coeff l) = AddMonoidAlgebra.single l ((ρ f).coeff l))
include hc ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear_coaction (a : A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear ρ (ρ a) = C a := by
  conv_lhs => rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurent_sum_C_mul_T (ρ a)]
  conv_rhs => rw [← hc a]
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.eval₂_tUnit_C_mul_T, RingHom.comp_apply, ha, single_eq_C_mul_T]
  change invert (C _ * T l) * T l = _
  rw [map_mul, invert_C, invert_T, mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_invert_coaction (a : A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear ρ (invert (ρ a)) = C a := by
  conv_lhs => rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurent_sum_C_mul_T (ρ a)]
  conv_rhs => rw [← hc a]
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [map_mul, invert_C, invert_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.eval₂_tUnit_C_mul_T, ha, single_eq_C_mul_T]
  rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear_shear (P : LaurentPolynomial A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear ρ P) = P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.eval₂_tUnit_C_mul_T, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear_coaction ρ hc ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear, eval₂_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_unshear (P : LaurentPolynomial A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear ρ P) = P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.eval₂_tUnit_C_mul_T, map_mul, RingHom.comp_apply]
    erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_invert_coaction ρ hc ha a]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear, eval₂_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.tUnit_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_bijective : Function.Bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear ρ) :=
  ⟨Function.LeftInverse.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unshear_shear ρ hc ha), Function.RightInverse.surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_unshear ρ hc ha)⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_comp_C (ρ : A →+* LaurentPolynomial A) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear ρ).comp C = ρ := by
  ext a; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear, eval₂_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentPolynomial_C_smooth : (C : A →+* LaurentPolynomial A).Smooth := by
  have h1 : (Polynomial.C : A →+* Polynomial A).Smooth := by
    rw [show (Polynomial.C : A →+* Polynomial A) = algebraMap A (Polynomial A) from rfl, RingHom.smooth_algebraMap]
    exact {}
  have h2 : (algebraMap (Polynomial A) (LaurentPolynomial A)).Smooth :=
    RingHom.Smooth.holdsForLocalizationAway (R := Polynomial A) (S := LaurentPolynomial A) (Polynomial.X : Polynomial A)
  have : (C : A →+* LaurentPolynomial A) = (algebraMap (Polynomial A) (LaurentPolynomial A)).comp Polynomial.C := by
    ext a; simp [algebraMap_eq_toLaurent]
  rw [this]
  exact h1.comp h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.coaction_smooth (ρ : A →+* LaurentPolynomial A)
    (hc : ∀ f : A, (ρ f).coeff.sum (fun _ a => a) = f)
    (ha : ∀ (f : A) (l : ℤ), ρ ((ρ f).coeff l) = AddMonoidAlgebra.single l ((ρ f).coeff l)) : ρ.Smooth := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_comp_C ρ]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentPolynomial_C_smooth.comp (RingHom.Smooth.of_bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_bijective ρ hc ha))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.map_coaction_eq_map_C (ρ : A →+* LaurentPolynomial A)
    (hc : ∀ f : A, (ρ f).coeff.sum (fun _ a => a) = f)
    (ha : ∀ (f : A) (l : ℤ), ρ ((ρ f).coeff l) = AddMonoidAlgebra.single l ((ρ f).coeff l))
    (I : Ideal A) (hI : ∀ g ∈ I, ∀ l : ℤ, (ρ g).coeff l ∈ I) : Ideal.map ρ I = Ideal.map C I := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurent_sum_C_mul_T (ρ g)]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hI g hg l))
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, ← hc g, map_finsuppSum]
    refine Ideal.sum_mem _ fun l _ => ?_
    have e : C ((ρ g).coeff l) = ρ ((ρ g).coeff l) * T (-l) := by
      rw [ha, single_eq_C_mul_T, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    show C ((ρ g).coeff l) ∈ _
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hI g hg l))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ringKrullDim_laurentPolynomial_le [IsNoetherianRing A] :
    ringKrullDim (LaurentPolynomial A) ≤ ringKrullDim A + 1 := by
  rw [← Polynomial.ringKrullDim_of_isNoetherianRing]
  refine (ringKrullDim_le_iff_height_le _).mpr fun P hP => ?_
  rw [← IsLocalization.height_under (Submonoid.powers (Polynomial.X : Polynomial A)) P]
  exact Ideal.height_le_ringKrullDim_of_isPrime

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentShear
