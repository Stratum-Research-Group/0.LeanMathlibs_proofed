import Desingularization.FunctorialResolution.Ingredients.FlatDescentAndRegularity
import Desingularization.FunctorialResolution.FaithfullyFlatDescent
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.HahnNormBounds
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent

open Desingularization.FunctorialResolution.FormalTubes TensorProduct

section

variable {k κ B C : Type u} [Field k] [Field κ] [Algebra k κ] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C]

noncomputable def pointComp (f : B →ₐ[k] C) {TB : B} {TC : C} (hT : f TB = TC) (z : HahnArc k κ C TC) : HahnArc k κ B TB :=
  ⟨z.toAlgHom.comp f, by simpa [hT] using z.parameter_ne_zero, by simpa [hT] using z.hahnNorm_parameter_lt_one⟩

@[simp] theorem pointComp_apply (f : B →ₐ[k] C) {TB : B} {TC : C} (hT : f TB = TC) (z : HahnArc k κ C TC) (b : B) :
    (pointComp f hT z).toAlgHom b = z.toAlgHom (f b) := rfl

theorem pointNorm_map (f : B →ₐ[k] C) {TB : B} {TC : C} (hT : f TB = TC) (z : HahnArc k κ C TC) (J : Ideal B) :
    supNorm z ((J.map f : Ideal C) : Set C) = supNorm (pointComp f hT z) (J : Set B) := by
  have hP := hahnNorm_properties
  apply le_antisymm
  · apply ValuativeCriterion.supNorm_le
    intro x hx
    have hx' : x ∈ Submodule.span C (⇑f '' (J : Set B)) := hx
    refine Submodule.span_induction
      (p := fun x _ => hahnNorm (z.toAlgHom x) ≤ supNorm (pointComp f hT z) (J : Set B)) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨b, hb, rfl⟩
      simpa using ValuativeCriterion.hahnNorm_apply_le_supNorm hP (pointComp f hT z) J hb
    · simpa [HahnNorm.hahnNorm_zero] using ValuativeCriterion.supNorm_nonneg hP (pointComp f hT z) J
    · intro x y _ _ hx hy
      rw [map_add]
      exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hy)
    · intro a x _ hx
      rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
      calc _ ≤ 1 * hahnNorm (z.toAlgHom x) :=
            mul_le_mul_of_nonneg_right (HahnNorm.hahnNorm_le_one _) (HahnNorm.hahnNorm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hx
  · apply ValuativeCriterion.supNorm_le
    intro b hb
    simpa using ValuativeCriterion.hahnNorm_apply_le_supNorm hP z (J.map f) (Ideal.mem_map_of_mem f hb)

end

section

variable {A : Type u} [CommRing A]

theorem mem_integralClosureIdeal_iff (I : Ideal A) (x : A) : x ∈ integralClosureOfIdeal I ↔ x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I := by
  rw [IntegralClosurePowers.mem_integralClosureSet_iff]
  simp only [integralClosureOfIdeal, IntegralClosurePowers.IsIntegralOverIdeal]
  constructor
  · rintro ⟨n, c, -, hc, h⟩
    exact ⟨n, c, hc, h⟩
  · rintro ⟨n, c, hc, h⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (1 : A) = 0 := by simpa using h
      have : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
      exact ⟨1, fun _ => 0, one_pos, fun i => Submodule.zero_mem _, Subsingleton.elim _ _⟩
    · exact ⟨n, c, hn, hc, h⟩

theorem map_mem_integralClosure {B : Type u} [CommRing B] (f : A →+* B) (I : Ideal A) {x : A} (hx : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I) :
    f x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet (I.map f) := by
  rw [IntegralClosurePowers.mem_integralClosureSet_iff] at hx ⊢
  exact hx.map f

theorem mem_integralClosure_of_mem {I : Ideal A} {x : A} (hx : x ∈ I) : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I := by
  exact (IntegralClosurePowers.mem_integralClosureSet_iff I x).2 (IntegralClosurePowers.IsIntegralOverIdeal.of_mem hx)

end

section

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra A B] [Algebra k B]
  [IsScalarTower k A B]

noncomputable def includeRightAlg : B →ₐ[k] B ⊗[A] B :=
  (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k

theorem includeLeft_algebraMap_eq_includeRight (a : A) :
    (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) (algebraMap A B a) = (includeRightAlg : B →ₐ[k] B ⊗[A] B) (algebraMap A B a) := by
  simp only [includeRightAlg, AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private theorem mem_of_mem_integralClosureSet_map_ringEquiv {P : Type u} [CommRing P] (σ : P ≃+* P)
    (a : Ideal P)
    (ha : ∀ x, x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet a → x ∈ a) (x : P)
    (hx : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet (a.map (σ : P →+* P))) :
    x ∈ a.map (σ : P →+* P) := by
  rw [IntegralClosurePowers.mem_integralClosureSet_iff] at hx
  obtain ⟨m, c, hc, hm⟩ := hx.map (σ.symm : P →+* P)
  have hle : (a.map (σ : P →+* P)).map (σ.symm : P →+* P) ≤ a := by
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro y hy
    simpa [Ideal.mem_comap] using hy
  have h2 : (σ.symm : P →+* P) x ∈ a := by
    apply ha
    rw [IntegralClosurePowers.mem_integralClosureSet_iff]
    exact ⟨m, c, fun i => Ideal.pow_right_mono hle i (hc i), hm⟩
  have h3 := Ideal.mem_map_of_mem (σ : P →+* P) h2
  simpa using h3

theorem exists_descended_ideal [Module.FaithfullyFlat A B] [Algebra.Smooth A B] (hft : Algebra.FiniteType k B)
    (hloc : ∀ (p : Ideal B) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (T : A) (hT : T ∈ nonZeroDivisors A) (J : Ideal B) (n : ℕ) (hTn : algebraMap A B T ^ n ∈ J)
    (hJ : Desingularization.FunctorialResolution.Ingredients.integralClosureSet J = (J : Set B))
    (hfun : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ z₁ z₂ : HahnArc k κ B (algebraMap A B T),
      (∀ a : A, z₁.toAlgHom (algebraMap A B a) = z₂.toAlgHom (algebraMap A B a)) →
        supNorm z₁ (J : Set B) = supNorm z₂ (J : Set B)) :
    ∃ J0 : Ideal A, J0.map (algebraMap A B) = J ∧ T ^ n ∈ J0 ∧ Desingularization.FunctorialResolution.Ingredients.integralClosureSet J0 = (J0 : Set A) := by
  classical
  have : Algebra.FiniteType k B := hft
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Algebra.FiniteType k (B ⊗[A] B) := Algebra.FiniteType.trans (S := B) hft inferInstance
  have : IsNoetherianRing (B ⊗[A] B) := Algebra.FiniteType.isNoetherianRing k (B ⊗[A] B)
  have hIC : IsIntegrallyClosed (B ⊗[A] B) := by
    refine NormalizationBaseChange.isIntegrallyClosed_of_localization_cover
      (ι := {m : Ideal (B ⊗[A] B) // m.IsMaximal})
      (fun m => @Ideal.primeCompl _ _ m.1 m.2.isPrime)
      (fun m => @Localization.AtPrime _ _ m.1 m.2.isPrime) (fun m => ?_) (fun m => ?_)
      (fun m hm => ⟨⟨m, hm⟩, fun x hx => hx⟩)
    · exact Localization.isLocalization
    · have := m.2.isPrime
      exact (SmoothOverNormal.isNormal_localization_of_smooth (A := B) (B := (B ⊗[A] B)) hloc m.1).2
  have hTP : (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) (algebraMap A B T) ∈ nonZeroDivisors (B ⊗[A] B) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    have hreg : IsSMulRegular (B ⊗[A] B) T := Module.Flat.isSMulRegular_of_nonZeroDivisors hT
    apply hreg
    show T • y = T • (0 : (B ⊗[A] B))
    rw [smul_zero, Algebra.smul_def, mul_comm]
    exact hy
  have hcl : ∀ x : (B ⊗[A] B), x ∈ Ingredients.integralClosureSet (J.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B)) → x ∈ J.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) := by
    have h := integral_closure_ideal_smooth_base_change B (B ⊗[A] B) J
    rw [hJ] at h
    have hfg : (⇑(Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B)) = ⇑(algebraMap B (B ⊗[A] B)) := by
      funext b
      simp [Algebra.TensorProduct.algebraMap_apply]
    have e : J.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) = J.map (algebraMap B (B ⊗[A] B)) := by
      simp only [Ideal.map, hfg]
    intro x hx
    rw [e] at hx ⊢
    have hx' : x ∈ ((Ideal.span (⇑(algebraMap B (B ⊗[A] B)) '' (J : Set B))) : Set (B ⊗[A] B)) := by
      rw [h]
      exact hx
    exact hx'
  let σ : (B ⊗[A] B) ≃+* (B ⊗[A] B) := (Algebra.TensorProduct.comm A B B).toRingEquiv
  have hR : J.map (includeRightAlg : B →ₐ[k] B ⊗[A] B) = (J.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B)).map (σ : (B ⊗[A] B) →+* (B ⊗[A] B)) := by
    have h1 : J.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) = J.map ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) : B →+* (B ⊗[A] B)) := rfl
    have h2 : J.map (includeRightAlg : B →ₐ[k] B ⊗[A] B) = J.map ((includeRightAlg : B →ₐ[k] B ⊗[A] B) : B →+* (B ⊗[A] B)) := rfl
    rw [h1, h2, Ideal.map_map]
    congr 1
  have hclL : integralClosureOfIdeal (J.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B)) = ((J.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) : Ideal (B ⊗[A] B)) : Set (B ⊗[A] B)) := by
    ext x
    rw [mem_integralClosureIdeal_iff]
    exact ⟨hcl x, fun hx => mem_integralClosure_of_mem hx⟩
  have hclR : integralClosureOfIdeal (J.map (includeRightAlg : B →ₐ[k] B ⊗[A] B)) = ((J.map (includeRightAlg : B →ₐ[k] B ⊗[A] B) : Ideal (B ⊗[A] B)) : Set (B ⊗[A] B)) := by
    ext x
    rw [mem_integralClosureIdeal_iff, hR]
    exact ⟨mem_of_mem_integralClosureSet_map_ringEquiv σ _ hcl x, fun hx => mem_integralClosure_of_mem hx⟩
  have key : J.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) = J.map (includeRightAlg : B →ₐ[k] B ⊗[A] B) := by
    refine FormalTubes.ideal_eq_of_forall_norm_eq k (B ⊗[A] B) ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) (algebraMap A B T)) _ _ inferInstance hIC
      inferInstance hTP ⟨n, ?_⟩ ⟨n, ?_⟩ hclL hclR ?_
    · rw [← map_pow]
      exact Ideal.mem_map_of_mem _ hTn
    · rw [includeLeft_algebraMap_eq_includeRight (k := k), ← map_pow]
      exact Ideal.mem_map_of_mem _ hTn
    · intro κ _ _ hκ y
      have hT2 : (includeRightAlg : B →ₐ[k] B ⊗[A] B) (algebraMap A B T) = (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) (algebraMap A B T) :=
        (includeLeft_algebraMap_eq_includeRight (k := k) T).symm
      rw [pointNorm_map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] B) rfl y J, pointNorm_map (includeRightAlg : B →ₐ[k] B ⊗[A] B) hT2 y J]
      refine hfun κ hκ _ _ fun a => ?_
      simp only [pointComp_apply]
      exact congrArg y.toAlgHom (includeLeft_algebraMap_eq_includeRight (k := k) a)
  have hdesc : (J.comap (algebraMap A B)).map (algebraMap A B) = J :=
    ideal_faithfully_flat_descent A B J key
  refine ⟨J.comap (algebraMap A B), hdesc, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_pow]
    exact hTn
  · ext x
    constructor
    · intro hx
      have h1 := map_mem_integralClosure (algebraMap A B) _ hx
      rw [hdesc, hJ] at h1
      exact h1
    · intro hx
      exact mem_integralClosure_of_mem hx

theorem pointNorm_congr {k κ B : Type u} [Field k] [Field κ] [Algebra k κ] [CommRing B] [Algebra k B] {T T' : B}
    (y : HahnArc k κ B T) (y' : HahnArc k κ B T') (h : ∀ a, y.toAlgHom a = y'.toAlgHom a) (X : Set B) : supNorm y X = supNorm y' X := by
  simp only [supNorm, h]

theorem pointNorm_map_algebraMap {κ : Type u} [Field κ] [Algebra k κ] {T : A} (y : HahnArc k κ A T)
    (z : HahnArc k κ B (algebraMap A B T)) (hz : ∀ a, z.toAlgHom (algebraMap A B a) = y.toAlgHom a) (I0 : Ideal A) :
    supNorm y (I0 : Set A) = supNorm z ((I0.map (algebraMap A B) : Ideal B) : Set B) := by
  have h1 := pointNorm_map (IsScalarTower.toAlgHom k A B) (TB := T) rfl z I0
  refine (pointNorm_congr y (pointComp (IsScalarTower.toAlgHom k A B) (TB := T) rfl z)
    (fun a => (hz a).symm) _).trans ?_
  exact h1.symm

theorem exists_descended_ideal_pointNorm [Module.FaithfullyFlat A B] [Algebra.Smooth A B] (hft : Algebra.FiniteType k B)
    (hloc : ∀ (p : Ideal B) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (T : A) (hT : T ∈ nonZeroDivisors A) (J : Ideal B) (n : ℕ) (hTn : algebraMap A B T ^ n ∈ J)
    (hJ : Desingularization.FunctorialResolution.Ingredients.integralClosureSet J = (J : Set B))
    (hfun : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ z₁ z₂ : HahnArc k κ B (algebraMap A B T),
      (∀ a : A, z₁.toAlgHom (algebraMap A B a) = z₂.toAlgHom (algebraMap A B a)) →
        supNorm z₁ (J : Set B) = supNorm z₂ (J : Set B)) :
    ∃ J0 : Ideal A, T ^ n ∈ J0 ∧ Desingularization.FunctorialResolution.Ingredients.integralClosureSet J0 = (J0 : Set A) ∧
      ∀ (κ : Type u) [Field κ] [Algebra k κ] (y : HahnArc k κ A T) (z : HahnArc k κ B (algebraMap A B T)),
        (∀ a : A, z.toAlgHom (algebraMap A B a) = y.toAlgHom a) → supNorm y (J0 : Set A) = supNorm z (J : Set B) := by
  obtain ⟨J0, hmap, hTn0, hJ0⟩ := exists_descended_ideal hft hloc T hT J n hTn hJ hfun
  refine ⟨J0, hTn0, hJ0, fun κ _ _ y z hz => ?_⟩
  rw [pointNorm_map_algebraMap y z hz J0, hmap]

end

end Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent
