import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.ReesIntegrality
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.Ingredients TensorProduct
open scoped nonZeroDivisors

namespace Desingularization.FunctorialResolution.IntegralClosureOfIdeals

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem algebraMap_mem_nonZeroDivisors [Module.Flat A B] {a : A} (ha : a ∈ A⁰) : algebraMap A B a ∈ B⁰ := by
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ha
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply h
  simp only [Algebra.smul_def, mul_zero]
  rw [mul_comm]
  exact hx

variable (A B) in
noncomputable def fractionRingMap [Module.Flat A B] : FractionRing A →ₐ[A] FractionRing B :=
  IsLocalization.liftAlgHom (M := A⁰) (f := Algebra.ofId A (FractionRing B)) fun y => by
    show IsUnit (algebraMap A (FractionRing B) y)
    rw [IsScalarTower.algebraMap_apply A B (FractionRing B)]
    exact IsLocalization.map_units (FractionRing B) (⟨_, algebraMap_mem_nonZeroDivisors y.2⟩ : B⁰)

theorem fractionRingMap_algebraMap [Module.Flat A B] (a : A) :
    fractionRingMap A B (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) (algebraMap A B a) := by
  rw [(fractionRingMap A B).commutes a, IsScalarTower.algebraMap_apply A B (FractionRing B)]

theorem fractionRingMap_comp [Module.Flat A B] :
    ((fractionRingMap A B : FractionRing A →ₐ[A] FractionRing B) : FractionRing A →+* FractionRing B).comp
      (algebraMap A (FractionRing A)) = (algebraMap B (FractionRing B)).comp (algebraMap A B) := by
  ext a
  exact fractionRingMap_algebraMap a

private theorem pow_mul_add_sum_scale {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) (z w : R) :
    w ^ (n + 1) * (z ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), f (i + 1) * z ^ (n - i)) =
      (z * w) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), (f (i + 1) * w ^ (i + 1)) * (z * w) ^ (n - i) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
    have hw : w ^ (n + 1) = w ^ (i + 1) * w ^ (n - i) := by rw [← pow_add]; congr 1; omega
    rw [hw]; ring

private theorem sum_range_succ_reflect {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) (x : R) :
    ∑ i ∈ Finset.range (n + 1), f (i + 1) * x ^ (n - i) =
      ∑ i ∈ Finset.range (n + 1), f (n + 1 - i) * x ^ i := by
  rw [← Finset.sum_range_reflect (fun i => f (n + 1 - i) * x ^ i) (n + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n + 1 := Finset.mem_range.mp hi
  congr 2
  omega

private theorem isIntegralOverIdeal_mk'_of_mem {J : Ideal A} {δ : A} (hδ : δ ∈ A⁰) {c : A}
    (hc : c ∈ integralClosureSet (Ideal.span {δ} * J)) :
    Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsIntegralOverIdeal J
      (IsLocalization.mk' (FractionRing A) c (⟨δ, hδ⟩ : A⁰)) := by
  obtain ⟨N, c', hc', heq⟩ :=
    (Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureSet_iff _ _).1 hc
  have hmem : ∀ j, ∃ a ∈ J ^ j, δ ^ j * a = c' j := fun j => by
    have := hc' j
    rw [mul_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul] at this
    exact this
  choose a ha hca using hmem
  have hz : IsLocalization.mk' (FractionRing A) c (⟨δ, hδ⟩ : A⁰) * algebraMap A (FractionRing A) δ =
      algebraMap A (FractionRing A) c := IsLocalization.mk'_spec _ _ _
  have hu : IsUnit (algebraMap A (FractionRing A) δ) :=
    IsLocalization.map_units (FractionRing A) (⟨δ, hδ⟩ : A⁰)
  cases N with
  | zero =>
    have h10 : (1 : A) = 0 := by simpa using heq
    have h01 : (0 : FractionRing A) = 1 := by
      rw [← map_zero (algebraMap A (FractionRing A)), ← h10, map_one]
    have := subsingleton_of_zero_eq_one h01
    exact ⟨0, fun _ => 0, fun _ => zero_mem _, Subsingleton.elim _ _⟩
  | succ n =>
    refine ⟨n, a, ha, ?_⟩
    rw [← (hu.pow (n + 1)).mul_right_eq_zero]
    have key := pow_mul_add_sum_scale n (fun j => algebraMap A (FractionRing A) (a j))
      (IsLocalization.mk' (FractionRing A) c (⟨δ, hδ⟩ : A⁰)) (algebraMap A (FractionRing A) δ)
    beta_reduce at key
    rw [key, hz]
    have hco : ∀ i, algebraMap A (FractionRing A) (a (i + 1)) * algebraMap A (FractionRing A) δ ^ (i + 1) =
        algebraMap A (FractionRing A) (c' (i + 1)) := fun i => by
      rw [← hca, map_mul, map_pow, mul_comm]
    simp only [hco]
    rw [← sum_range_succ_reflect n c' c] at heq
    have := congrArg (algebraMap A (FractionRing A)) heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at this
    exact this

theorem integralOverIdealSubmodule_map [Module.Flat A B]
    (hED : ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e)
    (hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' integralClosureSet J) : Set B) = {x | x ∈ integralClosureSet (J.map (algebraMap A B))})
    (J : Ideal A) :
    integralOverIdealSubmodule (FractionRing B) (J.map (algebraMap A B)) = Submodule.span B (fractionRingMap A B '' integralOverIdealSubmodule (FractionRing A) J) := by
  apply le_antisymm
  · intro y hy
    have hy' := (mem_integralOverIdealSubmodule).1 hy
    obtain ⟨δ, hδ, e, he⟩ := hED y (isIntegral_of_isIntegralOverIdeal hy')
    have hd : algebraMap A B δ ∈ B⁰ := algebraMap_mem_nonZeroDivisors hδ
    have heJ : e ∈ integralClosureSet ((Ideal.span {δ} * J).map (algebraMap A B)) := by
      apply Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureSet_of_integral
      obtain ⟨n, b, hb, hyeq⟩ := hy'
      refine ⟨n + 1, fun j => b j * algebraMap A B δ ^ j, fun j => ?_, ?_⟩
      · have hpow : ((Ideal.span {δ} * J).map (algebraMap A B)) ^ j =
            (Ideal.span {algebraMap A B δ}) ^ j * (J.map (algebraMap A B)) ^ j := by
          rw [← mul_pow, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
        beta_reduce
        rw [hpow, mul_comm (b j)]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j) (hb j)
      · have hr := sum_range_succ_reflect n (fun j => b j * algebraMap A B δ ^ j) e
        beta_reduce at hr ⊢
        rw [← hr]
        apply IsFractionRing.injective B (FractionRing B)
        have key := pow_mul_add_sum_scale n (fun j => algebraMap B (FractionRing B) (b j)) y
          (algebraMap B (FractionRing B) (algebraMap A B δ))
        beta_reduce at key
        rw [hyeq, mul_zero, show y * algebraMap B (FractionRing B) (algebraMap A B δ) =
          algebraMap B (FractionRing B) e by rw [mul_comm]; exact he] at key
        simp only [map_add, map_sum, map_mul, map_pow, map_zero]
        exact key.symm
    have he2 : e ∈ Submodule.span B (algebraMap A B '' integralClosureSet (Ideal.span {δ} * J)) := by
      have h := hIcl (Ideal.span {δ} * J)
      rw [Set.ext_iff] at h
      exact (h e).2 heJ
    have hT : ∀ x ∈ Submodule.span B (algebraMap A B '' integralClosureSet (Ideal.span {δ} * J)),
        ∃ t ∈ Submodule.span B (fractionRingMap A B '' integralOverIdealSubmodule (FractionRing A) J),
          algebraMap B (FractionRing B) x = algebraMap B (FractionRing B) (algebraMap A B δ) * t := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, rfl⟩ := hx
        refine ⟨fractionRingMap A B (IsLocalization.mk' (FractionRing A) c (⟨δ, hδ⟩ : A⁰)),
          Submodule.subset_span ⟨_, ?_, rfl⟩, ?_⟩
        · exact (mem_integralOverIdealSubmodule).2 (isIntegralOverIdeal_mk'_of_mem hδ hc)
        · have h2 := congrArg (fractionRingMap A B)
            (IsLocalization.mk'_spec (FractionRing A) c (⟨δ, hδ⟩ : A⁰))
          rw [map_mul, fractionRingMap_algebraMap, fractionRingMap_algebraMap] at h2
          rw [← h2]
          exact mul_comm _ _
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add x z _ _ hx hz =>
        obtain ⟨t₁, ht₁, e₁⟩ := hx
        obtain ⟨t₂, ht₂, e₂⟩ := hz
        exact ⟨t₁ + t₂, add_mem ht₁ ht₂, by rw [map_add, e₁, e₂, mul_add]⟩
      | smul b x _ hx =>
        obtain ⟨t, ht, e₁⟩ := hx
        refine ⟨b • t, Submodule.smul_mem _ b ht, ?_⟩
        rw [smul_eq_mul, map_mul, e₁, Algebra.smul_def]
        ring
    obtain ⟨t, ht, het⟩ := hT e he2
    have hyt : algebraMap B (FractionRing B) (algebraMap A B δ) * y =
        algebraMap B (FractionRing B) (algebraMap A B δ) * t := by rw [he, het]
    have hu := IsLocalization.map_units (FractionRing B) (⟨_, hd⟩ : B⁰)
    rw [hu.mul_left_cancel hyt]
    exact ht
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_integralOverIdealSubmodule] at hx ⊢
    obtain ⟨n, a, ha, heq⟩ := hx
    refine ⟨n, fun i => algebraMap A B (a i), fun i => ?_, ?_⟩
    · rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (ha i)
    · have h := congrArg (fractionRingMap A B) heq
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, fractionRingMap_algebraMap] at h
      exact h

end

end Desingularization.FunctorialResolution.IntegralClosureOfIdeals
