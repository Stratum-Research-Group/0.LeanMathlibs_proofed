import Desingularization.FunctorialResolution.RelativeIntegralClosure.FlatColon
import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.EssentiallySmooth
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open TensorProduct Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.IntegralClosureOfIdeals
open scoped nonZeroDivisors

namespace Desingularization.FunctorialResolution.RelativeIntegralClosure

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]

variable (A B) in
noncomputable def integralClosureTensorToFractionRing : integralClosure A (FractionRing A) ⊗[A] B →ₐ[A] FractionRing B :=
  Algebra.TensorProduct.lift ((fractionRingMap A B).comp (integralClosure A (FractionRing A)).val)
    (IsScalarTower.toAlgHom A B (FractionRing B)) (fun _ _ => Commute.all _ _)

theorem integralClosureTensorToFractionRing_tmul (c : integralClosure A (FractionRing A)) (b : B) :
    integralClosureTensorToFractionRing A B (c ⊗ₜ b) = fractionRingMap A B (c : FractionRing A) * algebraMap B (FractionRing B) b := by
  simp [integralClosureTensorToFractionRing]

theorem integralClosureTensorToFractionRing_isIntegral (t : integralClosure A (FractionRing A) ⊗[A] B) :
    IsIntegral B (integralClosureTensorToFractionRing A B t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact isIntegral_zero
  | tmul c b =>
    rw [integralClosureTensorToFractionRing_tmul]
    refine IsIntegral.mul ?_ isIntegral_algebraMap
    exact ((c.2 : IsIntegral A (c : FractionRing A)).map (fractionRingMap A B)).tower_top
  | add x y hx hy => rw [map_add]; exact hx.add hy

private lemma exists_algebraMap_mul_eq_includeRight (t : FractionRing A ⊗[A] B) :
    ∃ s ∈ A⁰, ∃ b : B, algebraMap A (FractionRing A ⊗[A] B) s * t =
      (Algebra.TensorProduct.includeRight : B →ₐ[A] FractionRing A ⊗[A] B) b := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, one_mem _, 0, by simp⟩
  | tmul x b =>
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective A⁰ x
    refine ⟨s, s.2, algebraMap A B a * b, ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      IsLocalization.mk'_spec', Algebra.TensorProduct.includeRight_apply, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨s, hs, b, hb⟩ := hx
    obtain ⟨s', hs', b', hb'⟩ := hy
    refine ⟨s * s', mul_mem hs hs', algebraMap A B s' * b + algebraMap A B s * b', ?_⟩
    simp only [map_add, map_mul, AlgHom.commutes]
    rw [← hb, ← hb']
    ring

private lemma tensorFractionRing_lift_injective :
    Function.Injective (Algebra.TensorProduct.lift (fractionRingMap A B)
      (IsScalarTower.toAlgHom A B (FractionRing B)) (fun _ _ => Commute.all _ _)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨s, hs, b, hb⟩ := exists_algebraMap_mul_eq_includeRight t
  have h1 := congrArg (Algebra.TensorProduct.lift (fractionRingMap A B)
      (IsScalarTower.toAlgHom A B (FractionRing B)) (fun _ _ => Commute.all _ _)) hb
  rw [map_mul, ht, mul_zero, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, IsScalarTower.coe_toAlgHom'] at h1
  have hb0 : b = 0 := IsFractionRing.injective B (FractionRing B) (by rw [← h1, map_zero])
  rw [hb0, map_zero] at hb
  have hu : IsUnit (algebraMap A (FractionRing A ⊗[A] B) s) := by
    rw [Algebra.TensorProduct.algebraMap_apply]
    exact (IsLocalization.map_units (FractionRing A) (⟨s, hs⟩ : A⁰)).map
      (Algebra.TensorProduct.includeLeftRingHom : FractionRing A →+* FractionRing A ⊗[A] B)
  exact hu.mul_right_eq_zero.mp hb

theorem integralClosureTensorToFractionRing_injective : Function.Injective (integralClosureTensorToFractionRing A B) := by
  have key : ∀ t, integralClosureTensorToFractionRing A B t =
      Algebra.TensorProduct.lift (fractionRingMap A B)
        (IsScalarTower.toAlgHom A B (FractionRing B)) (fun _ _ => Commute.all _ _)
        (LinearMap.rTensor B (integralClosure A (FractionRing A)).val.toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c b => simp [integralClosureTensorToFractionRing_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  intro x y h
  rw [key, key] at h
  exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
    (tensorFractionRing_lift_injective h)

private lemma isIntegralOverIdeal_top_of_isIntegral {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] {x : K} (hx : IsIntegral R x) : IsIntegralOverIdeal (⊤ : Ideal R) x := by
  obtain ⟨p, hpm, hp⟩ := hx
  cases hd : p.natDegree with
  | zero =>
    have h1 : p = 1 := by
      have h := Polynomial.Monic.as_sum hpm
      rw [hd] at h
      simpa using h
    subst h1
    rw [Polynomial.eval₂_one] at hp
    have := subsingleton_of_zero_eq_one hp.symm
    exact ⟨0, fun _ => 0, fun _ => Submodule.zero_mem _, Subsingleton.elim _ _⟩
  | succ n =>
    refine ⟨n, fun j => p.coeff (n + 1 - j), fun _ => by rw [Ideal.top_pow]; exact Submodule.mem_top, ?_⟩
    have h := Polynomial.Monic.as_sum hpm
    rw [hd] at h
    rw [h] at hp
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hp
    rw [← Finset.sum_range_reflect] at hp
    rw [← hp]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : n + 1 - (i + 1) = n - i := by omega
    have e2 : n + 1 - 1 - i = n - i := by omega
    simp only [e1, e2]

theorem integralClosureTensorToFractionRing_surj
    (hED : ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e)
    (hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' integralClosureSet J) : Set B) = {x | x ∈ integralClosureSet (J.map (algebraMap A B))})
    (y : integralClosure B (FractionRing B)) : ∃ t, integralClosureTensorToFractionRing A B t = y := by
  have hy : (y : FractionRing B) ∈
      integralOverIdealSubmodule (FractionRing B) (Ideal.map (algebraMap A B) ⊤) := by
    rw [Ideal.map_top, mem_integralOverIdealSubmodule]
    exact isIntegralOverIdeal_top_of_isIntegral (y.2 : IsIntegral B (y : FractionRing B))
  rw [integralOverIdealSubmodule_map hED hIcl ⊤] at hy
  let P : Submodule B (FractionRing B) :=
    { carrier := Set.range (integralClosureTensorToFractionRing A B)
      add_mem' := by
        rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
        exact ⟨s + t, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro b _ ⟨t, rfl⟩
        refine ⟨Algebra.TensorProduct.includeRight b * t, ?_⟩
        rw [map_mul, Algebra.smul_def, Algebra.TensorProduct.includeRight_apply,
          integralClosureTensorToFractionRing_tmul]
        simp }
  have hle : Submodule.span B (fractionRingMap A B '' (integralOverIdealSubmodule (FractionRing A) (⊤ : Ideal A) : Set (FractionRing A))) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    have hzi : IsIntegral A z := isIntegral_of_isIntegralOverIdeal (mem_integralOverIdealSubmodule.mp hz)
    exact ⟨(⟨z, hzi⟩ : integralClosure A (FractionRing A)) ⊗ₜ (1 : B),
      by rw [integralClosureTensorToFractionRing_tmul, map_one, mul_one]⟩
  obtain ⟨t, ht⟩ := hle hy
  exact ⟨t, ht⟩

variable (A B) in
noncomputable def integralClosureTensorEquiv
    (hED : ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e)
    (hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' integralClosureSet J) : Set B) = {x | x ∈ integralClosureSet (J.map (algebraMap A B))}) :
    integralClosure A (FractionRing A) ⊗[A] B ≃+* integralClosure B (FractionRing B) :=
  RingEquiv.ofBijective ((integralClosureTensorToFractionRing A B).toRingHom.codRestrict (integralClosure B (FractionRing B))
      (fun t => integralClosureTensorToFractionRing_isIntegral t))
    ⟨fun x y h => integralClosureTensorToFractionRing_injective (congrArg Subtype.val h),
      fun y => by
        obtain ⟨t, ht⟩ := integralClosureTensorToFractionRing_surj hED hIcl y
        exact ⟨t, Subtype.ext ht⟩⟩

theorem integralClosureTensorEquiv_includeRight
    (hED : ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e)
    (hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' integralClosureSet J) : Set B) = {x | x ∈ integralClosureSet (J.map (algebraMap A B))}) :
    ((integralClosureTensorEquiv A B hED hIcl : _ ≃+* _) : _ →+* _).comp
        (Algebra.TensorProduct.includeRight :
          B →ₐ[A] integralClosure A (FractionRing A) ⊗[A] B).toRingHom =
      algebraMap B (integralClosure B (FractionRing B)) := by
  refine RingHom.ext fun b => Subtype.ext ?_
  show integralClosureTensorToFractionRing A B (Algebra.TensorProduct.includeRight b) =
    algebraMap B (FractionRing B) b
  rw [Algebra.TensorProduct.includeRight_apply, integralClosureTensorToFractionRing_tmul]
  simp

end Desingularization.FunctorialResolution.RelativeIntegralClosure
