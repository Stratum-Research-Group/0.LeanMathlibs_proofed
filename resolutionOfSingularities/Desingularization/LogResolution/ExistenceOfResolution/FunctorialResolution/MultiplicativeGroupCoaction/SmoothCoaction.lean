import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.NormalActionHomogeneity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.SmoothCoaction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.smooth_laurentPolynomial_C (A : Type u) [CommRing A] :
    (LaurentPolynomial.C : A →+* LaurentPolynomial A).Smooth := by
  have h1 : (Polynomial.C : A →+* Polynomial A).Smooth := by
    have : Algebra.Smooth A (MvPolynomial Unit A) := ⟨inferInstance, inferInstance⟩
    have h : Algebra.Smooth A (Polynomial A) := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv A Unit)
    exact (RingHom.smooth_algebraMap (R := A) (S := Polynomial A)).mpr h
  have h2 : (Polynomial.toLaurent : Polynomial A →+* LaurentPolynomial A).Smooth := by
    have h : Algebra.Smooth (Polynomial A) (LaurentPolynomial A) :=
      Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial A)
    have := (RingHom.smooth_algebraMap (R := Polynomial A) (S := LaurentPolynomial A)).mpr h
    convert this using 1
  have := h1.comp h2
  convert this using 1
  exact RingHom.ext fun a => by simp

open LaurentPolynomial in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit (A : Type u) [CommRing A] : (LaurentPolynomial A)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

open LaurentPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit_zpow (A : Type u) [CommRing A] (n : ℤ) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A ^ n : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    show T _ * T 1 = _
    rw [← T_add]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    show T _ * T (-1) = _
    rw [← T_add]; rfl

open LaurentPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit_inv_zpow (A : Type u) [CommRing A] (n : ℤ) :
    (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)⁻¹ ^ n : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) = T (-n) := by
  rw [inv_zpow', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit_zpow]

open LaurentPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_C_mul_T {A B : Type u} [CommRing A] [CommRing B] (f : A →+* LaurentPolynomial B) (b : A) (n : ℤ) :
    eval₂ f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit B) (C b * T n) = f b * T n := by
  rw [_root_.LaurentPolynomial.eval₂_C_mul_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit_zpow]

open LaurentPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_inv_C_mul_T {A : Type u} [CommRing A] (b : A) (n : ℤ) :
    eval₂ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)⁻¹ (C b * T n) = C b * T (-n) := by
  rw [_root_.LaurentPolynomial.eval₂_C_mul_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit_inv_zpow]

section
open LaurentPolynomial
variable {A : Type u} [CommRing A] (ρ : A →+* LaurentPolynomial A)
  (hcu : ∀ a : A, (ρ a).coeff.sum (fun _ x => x) = a)
  (hca : ∀ (a : A) (l : ℤ), ρ ((ρ a).coeff l) = AddMonoidAlgebra.single l ((ρ a).coeff l))
include hcu hca

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentPolynomial_C_eq_sum_coeff (a : A) : (C a : LaurentPolynomial A) = ∑ l ∈ (ρ a).coeff.support, C ((ρ a).coeff l) := by
  conv_lhs => rw [← hcu a]
  unfold Finsupp.sum
  rw [map_sum]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.shear_inverse_shear_coaction (a : A) : eval₂ ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A) ((eval₂ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)⁻¹).comp ρ a) = C a := by
  rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eq_sum_C_mul_T (ρ a), map_sum, map_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentPolynomial_C_eq_sum_coeff ρ hcu hca a]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_inv_C_mul_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_C_mul_T, hca, single_eq_C_mul_T, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.inverse_shear_coaction (a : A) : eval₂ ((eval₂ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)⁻¹).comp ρ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A) (ρ a) = C a := by
  conv_lhs => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eq_sum_C_mul_T (ρ a)]
  rw [map_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentPolynomial_C_eq_sum_coeff ρ hcu hca a]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_C_mul_T, RingHom.comp_apply, hca, single_eq_C_mul_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_inv_C_mul_T, mul_assoc, ← T_add, neg_add_cancel,
    T_zero, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_laurentVariableUnit_T (f : A →+* LaurentPolynomial A) (n : ℤ) : eval₂ f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A) (T n) = T n := by
  rw [eval₂_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ringHom_eq_self_of_fixes_C_T (F : LaurentPolynomial A →+* LaurentPolynomial A) (hC : ∀ a, F (C a) = C a)
    (hT : ∀ n, F (T n) = T n) : ∀ z, F z = z := by
  intro z
  induction z using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | C_mul_T n a => rw [map_mul, hC, hT]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.shear_bijective : Function.Bijective (eval₂ ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨eval₂ ((eval₂ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)⁻¹).comp ρ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A), ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ringHom_eq_self_of_fixes_C_T ρ hcu hca ((eval₂ ((eval₂ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)⁻¹).comp ρ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)).comp (eval₂ ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)))
      (fun a => by rw [RingHom.comp_apply, eval₂_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.inverse_shear_coaction ρ hcu hca])
      (fun n => by rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_laurentVariableUnit_T ρ hcu hca, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_laurentVariableUnit_T ρ hcu hca])
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ringHom_eq_self_of_fixes_C_T ρ hcu hca ((eval₂ ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)).comp (eval₂ ((eval₂ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)⁻¹).comp ρ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)))
      (fun a => by rw [RingHom.comp_apply, eval₂_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.shear_inverse_shear_coaction ρ hcu hca])
      (fun n => by rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_laurentVariableUnit_T ρ hcu hca, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eval₂_laurentVariableUnit_T ρ hcu hca])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.coaction_smooth : ρ.Smooth := by
  have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.smooth_laurentPolynomial_C A).comp (RingHom.Smooth.of_bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.shear_bijective ρ hcu hca))
  convert h using 1
  exact RingHom.ext fun a => by rw [RingHom.comp_apply, eval₂_C]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projection_and_action_smooth : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ProjectionAndActionSmooth.{u} := by
  intro X c hc U hU
  obtain ⟨-, -, hcu, hca, -, -⟩ := hc
  have h1 : Smooth (Spec.map (CommRingCat.ofHom
      (LaurentPolynomial.C : Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)))) :=
    HasRingHomProperty.Spec_iff.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.smooth_laurentPolynomial_C _)
  have h2 : Smooth (Spec.map (CommRingCat.ofHom (c.coaction U))) :=
    HasRingHomProperty.Spec_iff.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.coaction_smooth (c.coaction U) (hcu U hU) (hca U hU))
  have h4 : IsOpenImmersion (IsAffineOpen.fromSpec (X := X) (U := U.1) U.2) :=
    IsAffineOpen.isOpenImmersion_fromSpec (hU := U.2)
  have h3 : Smooth (IsAffineOpen.fromSpec (X := X) (U := U.1) U.2) := inferInstance
  exact ⟨MorphismProperty.comp_mem @Smooth _ _ h1 h3, MorphismProperty.comp_mem @Smooth _ _ h2 h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.SmoothCoaction
