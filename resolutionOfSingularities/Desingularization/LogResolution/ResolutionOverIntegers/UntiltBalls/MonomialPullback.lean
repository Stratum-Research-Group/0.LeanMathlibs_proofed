import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x y : K} :
    x ∈ spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem exists_mul_eq_of_pullback_eq_spanIn_singleton {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R R' : Subalgebra k K} [IsLocalRing R'] (hdom : Dominates R' R)
    (Xa X1 X2 W : K) (hπR : pullback F.X F.π R = spanIn R {Xa}) (hπR' : pullback F.X F.π R' = spanIn R' {X2})
    (hXa : Xa = X1 * W) (hW : IsUnitIn R' W) (hzero : X1 = 0 → X2 = 0) :
    (∃ r ∈ R', X1 = r * X2) ∧ (∃ r ∈ R', X2 = r * X1) := by
  have hXaR : Xa ∈ pullback F.X F.π R := by
    rw [hπR]
    exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul Xa).symm⟩
  constructor
  · have h := pullback_mono_of_dominates F.X F.π hdom hXaR
    rw [hπR'] at h
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 h
    refine ⟨W⁻¹ * r, mul_mem hW.2.2 hr, ?_⟩
    rw [mul_assoc, ← e, hXa, mul_comm X1, ← mul_assoc, inv_mul_cancel₀ hW.2.1, one_mul]
  · by_cases h0 : ∃ R0 ∈ F.X, Dominates R R0
    · obtain ⟨R0, hR0, hd⟩ := h0
      have hX2 : X2 ∈ pullback F.X F.π R' := by
        rw [hπR']
        exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul X2).symm⟩
      have h1 := pullback_subset_spanIn_pullback_of_dominates F hdom hR0 hd hX2
      rw [hπR] at h1
      obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (spanIn_spanIn_subset hdom.1 {Xa} h1)
      exact ⟨r * W, mul_mem hr hW.1, by rw [e, hXa]; ring⟩
    · have hempty : {f | ∃ R0 ∈ F.X, Dominates R R0 ∧ f ∈ F.π R0} = (∅ : Set K) := by
        ext f
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨R0, hR0, hd, -⟩
        exact h0 ⟨R0, hR0, hd⟩
      have hXa0 : Xa = 0 := by
        have := hXaR
        unfold pullback spanIn at this
        rw [hempty, Submodule.span_empty] at this
        simpa using this
      have hX10 : X1 = 0 := by
        rw [hXa] at hXa0
        exact (mul_eq_zero.1 hXa0).resolve_right hW.2.1
      exact ⟨0, zero_mem _, by rw [hzero hX10, zero_mul]⟩

theorem not_isUnitIn_of_one_not_mem_pullback {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R R' : Subalgebra k K} (hdom : Dominates R' R) (Xa : K)
    (hπR : pullback F.X F.π R = spanIn R {Xa}) (h1 : (1 : K) ∉ pullback F.X F.π R') : ¬ IsUnitIn R' Xa := by
  intro hu
  apply h1
  have hXaR : Xa ∈ pullback F.X F.π R := by
    rw [hπR]
    exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul Xa).symm⟩
  have h := pullback_mono_of_dominates F.X F.π hdom hXaR
  unfold pullback spanIn at h ⊢
  have hm := Submodule.smul_mem _ (⟨Xa⁻¹, hu.2.2⟩ : R') h
  have e : (⟨Xa⁻¹, hu.2.2⟩ : R') • Xa = 1 := by
    show Xa⁻¹ * Xa = 1
    exact inv_mul_cancel₀ hu.2.1
  rw [e] at hm
  exact hm

theorem prod_pow_eq_zero_of_support_le {n : ℕ} (y : Fin n → K) (β α : Fin n → ℕ) (hβ : ∀ l, β l ≠ 0 → α l ≠ 0)
    (h : ∏ l, y l ^ β l = 0) : ∏ l, y l ^ α l = 0 := by
  obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h
  have hb : β l ≠ 0 := by
    intro hb
    rw [hb, pow_zero] at hl
    exact one_ne_zero hl
  have hy : y l = 0 := (pow_eq_zero_iff hb).1 hl
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hy, zero_pow (hβ l hb)])

theorem exists_ne_zero_mem_of_not_isUnitIn_prod_pow {n : ℕ} {A : Subalgebra k K} {q : Ideal A} (_hq : q.IsPrime) (y : Fin n → A)
    (β : Fin n → ℕ) (h : ¬ IsUnitIn (localizationAt A q) (∏ l, ((y l : A) : K) ^ β l)) : ∃ l, β l ≠ 0 ∧ y l ∈ q := by
  by_contra hc
  push Not at hc
  apply h
  refine isUnitIn_prod _ _ (fun l _ => ?_)
  by_cases hb : β l = 0
  · rw [hb, pow_zero]
    exact isUnitIn_one _
  · exact isUnitIn_pow (isUnitIn_localizationAt_of_not_mem (hc l hb)) _

theorem spanIn_singleton_eq_of_mul_eq_of_mul_eq {R : Subalgebra k K} {x y r1 r2 : K} (h1 : r1 ∈ R) (h2 : r2 ∈ R) (e1 : x = r1 * y)
    (e2 : y = r2 * x) : spanIn R {y} = spanIn R {x} := by
  ext z
  simp only [mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r * r2, mul_mem hr h2, by rw [e2]; ring⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r * r1, mul_mem hr h1, by rw [e1]; ring⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
