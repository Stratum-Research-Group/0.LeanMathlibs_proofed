import Mathlib

universe u

open CategoryTheory AlgebraicGeometry Polynomial

noncomputable section

namespace LargeCharacteristic.BlowUp

section Rees

variable {R : Type u} [CommRing R]

def reesGrading (J : Ideal R) (n : ℕ) : Submodule R (reesAlgebra J) :=
  Submodule.comap (reesAlgebra J).val.toLinearMap
    (LinearMap.range (Polynomial.monomial n : R →ₗ[R] R[X]))

theorem mem_reesGrading_iff (J : Ideal R) (n : ℕ) (f : reesAlgebra J) :
    f ∈ reesGrading J n ↔ ∃ a : R, Polynomial.monomial n a = (f : R[X]) :=
  Iff.rfl

private theorem reesGrading_coeff_eq_zero {J : Ideal R} {n i : ℕ} {f : reesAlgebra J}
    (hf : f ∈ reesGrading J n) (h : i ≠ n) : (f : R[X]).coeff i = 0 := by
  obtain ⟨a, ha⟩ := (mem_reesGrading_iff J n f).1 hf
  rw [← ha, Polynomial.coeff_monomial_apply, if_neg (Ne.symm h)]

private theorem reesGrading_gradedMonoid (J : Ideal R) :
    SetLike.GradedMonoid (reesGrading J) where
  one_mem := (mem_reesGrading_iff J 0 1).2 ⟨1, by simp⟩
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨a, ha⟩ := (mem_reesGrading_iff J i x).1 hx
    obtain ⟨b, hb⟩ := (mem_reesGrading_iff J j y).1 hy
    refine (mem_reesGrading_iff J (i + j) (x * y)).2 ⟨a * b, ?_⟩
    rw [Subalgebra.coe_mul, ← ha, ← hb, monomial_mul_monomial]

private theorem reesGrading_isInternal (J : Ideal R) : DirectSum.IsInternal (reesGrading J) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro n
    have hle : (⨆ (j) (_ : j ≠ n), reesGrading J j) ≤
        Submodule.comap (reesAlgebra J).val.toLinearMap
          (LinearMap.ker (Polynomial.lcoeff R n)) :=
      iSup₂_le fun j hj y hy => by
        simp only [Submodule.mem_comap, LinearMap.mem_ker, Polynomial.lcoeff_apply]
        exact reesGrading_coeff_eq_zero hy (Ne.symm hj)
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 := hle hx'
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Polynomial.lcoeff_apply] at h1
    obtain ⟨a, ha⟩ := (mem_reesGrading_iff J n x).1 hx
    change ((x : R[X])).coeff n = 0 at h1
    rw [← ha, coeff_monomial_same] at h1
    apply Subtype.ext
    rw [← ha, h1]
    simp
  · rw [eq_top_iff]
    rintro ⟨f, hf⟩ -
    have hf' := (mem_reesAlgebra_iff J f).1 hf
    have e : (⟨f, hf⟩ : reesAlgebra J) = ∑ n ∈ f.support,
        (⟨monomial n (f.coeff n), reesAlgebra.monomial_mem.2 (hf' n)⟩ : reesAlgebra J) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      exact f.as_sum_support
    rw [e]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.mem_iSup_of_mem n ((mem_reesGrading_iff J n _).2 ⟨f.coeff n, rfl⟩)

theorem reesGrading_gradedAlgebra (J : Ideal R) : Nonempty (GradedAlgebra (reesGrading J)) :=
  ⟨{ toGradedMonoid := reesGrading_gradedMonoid J,
     toDecomposition := (reesGrading_isInternal J).chooseDecomposition }⟩

noncomputable instance reesGrading.gradedAlgebra (J : Ideal R) : GradedAlgebra (reesGrading J) :=
  Classical.choice (reesGrading_gradedAlgebra J)

theorem reesGrading_zero_bijective (J : Ideal R) :
    Function.Bijective (algebraMap R (reesGrading J 0)) := by
  have key : ∀ r : R, (((algebraMap R (reesGrading J 0) r : reesAlgebra J) : R[X])) =
      Polynomial.C r := fun r => rfl
  constructor
  · intro r s h
    have := congrArg (fun x : reesGrading J 0 => ((x : reesAlgebra J) : R[X])) h
    simpa [key] using this
  · rintro ⟨f, a, ha⟩
    refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
    rw [key]
    simpa using ha

private theorem reesGrading_isScalarTower (J : Ideal R) :
    IsScalarTower R (reesGrading J 0) (reesAlgebra J) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem reesGrading_finiteType (J : Ideal R) (hJ : J.FG) :
    Algebra.FiniteType (reesGrading J 0) (reesAlgebra J) := by
  have : Algebra.FiniteType R (reesAlgebra J) :=
    (Subalgebra.fg_iff_finiteType _).1 (reesAlgebra.fg hJ)
  have := reesGrading_isScalarTower J
  exact Algebra.FiniteType.of_restrictScalars_finiteType R (reesGrading J 0) (reesAlgebra J)

def reesDegOne (J : Ideal R) {g : R} (hg : g ∈ J) : reesAlgebra J :=
  ⟨Polynomial.monomial 1 g, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩

theorem reesDegOne_mem (J : Ideal R) {g : R} (hg : g ∈ J) :
    reesDegOne J hg ∈ reesGrading J 1 :=
  ⟨g, rfl⟩

end Rees

section Chart

variable {R : Type u} [CommRing R]

def blowUpChart (J : Ideal R) (g : R) : Subalgebra R (Localization.Away g) :=
  Algebra.adjoin R
    ((fun a => IsLocalization.mk' (Localization.Away g) a
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)) '' (J : Set R))

private theorem blowUpChart_powers_mul (g : R) (n m : ℕ) :
    (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) * ⟨g ^ m, m, rfl⟩ = ⟨g ^ (n + m), n + m, rfl⟩ :=
  Subtype.ext (pow_add g n m).symm

private theorem blowUpChart_powers_zero (g : R) :
    (⟨g ^ 0, 0, rfl⟩ : Submonoid.powers g) = 1 :=
  Subtype.ext (pow_zero g)

private theorem blowUpChart_powers_one (g : R) :
    (⟨g ^ 1, 1, rfl⟩ : Submonoid.powers g) = ⟨g, Submonoid.mem_powers g⟩ :=
  Subtype.ext (pow_one g)

theorem mem_blowUpChart_iff (J : Ideal R) {g : R} (hg : g ∈ J) (x : Localization.Away g) :
    x ∈ blowUpChart J g ↔ ∃ (n : ℕ) (a : R), a ∈ J ^ n ∧
      x = IsLocalization.mk' (Localization.Away g) a
        (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨1, a, by simpa using ha, by rw [blowUpChart_powers_one]⟩
    | algebraMap r =>
      exact ⟨0, r, by simp, by rw [blowUpChart_powers_zero, IsLocalization.mk'_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, a, ha, rfl⟩ := hx
      obtain ⟨m, b, hb, rfl⟩ := hy
      refine ⟨n + m, a * g ^ m + b * g ^ n, ?_, ?_⟩
      · rw [pow_add]
        refine Ideal.add_mem _ (Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hg m)) ?_
        rw [mul_comm (J ^ n)]
        exact Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hg n)
      · rw [← IsLocalization.mk'_add, blowUpChart_powers_mul]
    | mul x y _ _ hx hy =>
      obtain ⟨n, a, ha, rfl⟩ := hx
      obtain ⟨m, b, hb, rfl⟩ := hy
      refine ⟨n + m, a * b, ?_, ?_⟩
      · rw [pow_add]
        exact Ideal.mul_mem_mul ha hb
      · rw [← IsLocalization.mk'_mul, blowUpChart_powers_mul]
  · rintro ⟨n, a, ha, rfl⟩
    induction n generalizing a with
    | zero =>
      rw [blowUpChart_powers_zero, IsLocalization.mk'_one]
      exact Subalgebra.algebraMap_mem _ a
    | succ n ih =>
      rw [pow_succ'] at ha
      have e : (⟨g ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers g) =
          ⟨g, Submonoid.mem_powers g⟩ * ⟨g ^ n, n, rfl⟩ := Subtype.ext (pow_succ' g n)
      rw [e]
      set t : Submonoid.powers g := ⟨g, Submonoid.mem_powers g⟩ * ⟨g ^ n, n, rfl⟩ with ht
      let P : Ideal R := Submodule.comap
        (LinearMap.mulRight R (IsLocalization.mk' (Localization.Away g) (1 : R) t) ∘ₗ
          Algebra.linearMap R (Localization.Away g))
        (Subalgebra.toSubmodule (blowUpChart J g))
      have hP : ∀ c : R, c ∈ P ↔ IsLocalization.mk' (Localization.Away g) c t ∈ blowUpChart J g := by
        intro c
        rw [IsLocalization.mk'_eq_mul_mk'_one c t]
        rfl
      have hle : J * J ^ n ≤ P := by
        rw [Ideal.mul_le]
        intro x hx y hy
        rw [hP, ht, IsLocalization.mk'_mul]
        have h1 : IsLocalization.mk' (Localization.Away g) x
            (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g) ∈ blowUpChart J g :=
          Algebra.subset_adjoin (Set.mem_image_of_mem _ hx)
        exact Subalgebra.mul_mem _ h1 (ih y hy)
      exact (hP a).1 (hle ha)

theorem blowUpChart_map_eq_span (J : Ideal R) {g : R} (hg : g ∈ J) :
    J.map (algebraMap R (blowUpChart J g)) = Ideal.span {algebraMap R (blowUpChart J g) g} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    refine ⟨⟨IsLocalization.mk' (Localization.Away g) a
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g), Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    exact IsLocalization.mk'_spec _ _ _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hg

theorem blowUpChart_algebraMap_mem_nonZeroDivisors (J : Ideal R) (g : R) :
    algebraMap R (blowUpChart J g) g ∈ nonZeroDivisors (blowUpChart J g) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  have hu : IsUnit (algebraMap R (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  have h1 : (x : Localization.Away g) * algebraMap R (Localization.Away g) g = 0 := by
    simpa using congrArg Subtype.val hx
  exact Subtype.ext (by simpa using hu.mul_left_eq_zero.mp h1)

end Chart

noncomputable def specIdealSheaf {R : CommRingCat.{u}} (a : Ideal R) :
    (Spec R).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (a.map (Scheme.ΓSpecIso R).inv.hom)

end LargeCharacteristic.BlowUp
