import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
namespace Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def idealSpan (A : Subalgebra k K) (T : Set K) : Ideal A := Ideal.span (Subtype.val ⁻¹' T)

theorem map_idealSpan (A : Subalgebra k K) {T : Set K} (hT : T ⊆ A) :
    Submodule.map (Algebra.ofId A K).toLinearMap (idealSpan A T) = Submodule.span A T := by
  unfold idealSpan
  rw [Ideal.span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hT hx⟩, hx, rfl⟩

theorem mem_spanIn_iff_mem_idealSpan {A : Subalgebra k K} {T : Set K} (hT : T ⊆ A) {x : A} :
    (x : K) ∈ Desingularization.LogRegularModels.spanIn A T ↔ x ∈ idealSpan A T := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [← map_idealSpan A hT]
  constructor
  · rintro ⟨y, hy, e⟩
    have : y = x := Subtype.ext e
    exact this ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem spanIn_subset_of_subset {A : Subalgebra k K} {T : Set K} (hT : T ⊆ A) : Desingularization.LogRegularModels.spanIn A T ⊆ A :=
  fun x hx => mem_of_mem_span_of_subset hT x hx

theorem spanIn_spanIn (A : Subalgebra k K) (T : Set K) : Desingularization.LogRegularModels.spanIn A (Desingularization.LogRegularModels.spanIn A T) = Desingularization.LogRegularModels.spanIn A T := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem subset_spanIn (A : Subalgebra k K) (T : Set K) : T ⊆ Desingularization.LogRegularModels.spanIn A T := fun _ h => subset_span h

theorem spanIn_subset_spanIn_of_le {A B : Subalgebra k K} (h : A ≤ B) {T T' : Set K} (hT : T ⊆ Desingularization.LogRegularModels.spanIn B T') :
    Desingularization.LogRegularModels.spanIn A T ⊆ Desingularization.LogRegularModels.spanIn B T' := by
  intro x hx
  have : x ∈ span B ((span A T : Submodule A K) : Set K) := subset_span hx
  rw [span_coe_span_of_le h] at this
  have h2 : span B T ≤ span B T' := by
    rw [span_le]
    exact hT
  exact h2 this

theorem spanIn_spanIn_of_le {A B : Subalgebra k K} (h : A ≤ B) (T : Set K) : Desingularization.LogRegularModels.spanIn B (Desingularization.LogRegularModels.spanIn A T) = Desingularization.LogRegularModels.spanIn B T := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [span_coe_span_of_le h]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem mem_rad_iff_mem_radical {A : Subalgebra k K} {T : Set K} (hT : T ⊆ A) {x : A} :
    (x : K) ∈ Desingularization.LogRegularModels.radical A T ↔ x ∈ (idealSpan A T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, (mem_spanIn_iff_mem_idealSpan hT).1 ?_⟩
    simpa using hn
  · rintro ⟨n, hn⟩
    refine ⟨x.2, n, ?_⟩
    have := (mem_spanIn_iff_mem_idealSpan hT).2 hn
    simpa using this

theorem rad_subset {A : Subalgebra k K} {T : Set K} : Desingularization.LogRegularModels.radical A T ⊆ A := fun _ h => h.1

theorem rad_spanIn (A : Subalgebra k K) (T : Set K) : Desingularization.LogRegularModels.radical A (Desingularization.LogRegularModels.spanIn A T) = Desingularization.LogRegularModels.radical A T := by
  unfold Desingularization.LogRegularModels.radical
  rw [spanIn_spanIn]

theorem spanIn_subset_rad {A : Subalgebra k K} {T : Set K} (hT : T ⊆ A) : Desingularization.LogRegularModels.spanIn A T ⊆ Desingularization.LogRegularModels.radical A T :=
  fun x hx => ⟨spanIn_subset_of_subset hT hx, 1, by simpa using hx⟩

theorem spanIn_rad {A : Subalgebra k K} {T : Set K} (hT : T ⊆ A) : Desingularization.LogRegularModels.spanIn A (Desingularization.LogRegularModels.radical A T) = Desingularization.LogRegularModels.radical A T := by
  apply Set.Subset.antisymm _ (subset_spanIn _ _)
  intro x hx
  have hrad : Desingularization.LogRegularModels.radical A T ⊆ A := fun _ h ↦ h.1
  have hx' : x ∈ A := spanIn_subset_of_subset hrad hx
  have : (⟨x, hx'⟩ : A) ∈ idealSpan A (Desingularization.LogRegularModels.radical A T) := (mem_spanIn_iff_mem_idealSpan hrad).1 hx
  have h2 : idealSpan A (Desingularization.LogRegularModels.radical A T) ≤ (idealSpan A T).radical := by
    unfold idealSpan
    rw [Ideal.span_le]
    intro y hy
    exact (mem_rad_iff_mem_radical hT).1 hy
  exact (mem_rad_iff_mem_radical hT).2 (h2 this)

theorem not_mem_of_isUnit_locAt {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {c : A}
    (hc : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) c) : c ∉ P := by
  intro hcP
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hP).1 hc.2.2
  apply hb
  have ha : (a : K) = (c : K)⁻¹ * b := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  have : (b : K) = c * a := by rw [ha, mul_inv_cancel_left₀ hc.2.1]
  have : b = c * a := Subtype.ext (by simpa using this)
  rw [this]
  exact P.mul_mem_right a hcP

theorem rad_spanIn_eq_of_isLocalizationOf {A R : Subalgebra k K} (span_loc : ∀ {S : Set K} {x : K}, (x ∈ Desingularization.LogRegularModels.spanIn R S ↔ ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ b * x ∈ Desingularization.LogRegularModels.spanIn A S))
    (hAR : IsLocalizationOf A R) {T : Set K} (hT : T ⊆ A) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.radical A T) := by
  rw [rad_spanIn]
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, n, hn⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hAR.2 f hfR
    obtain ⟨c, hc, hcU, hcn⟩ := span_loc.1 hn
    have hb0 : (b : K) ≠ 0 := hbU.2.1
    have hc0 : (c : K) ≠ 0 := hcU.2.1
    have h1 : c * a ^ n ∈ Desingularization.LogRegularModels.spanIn A T := by
      have := Submodule.smul_mem (span A T) (⟨b ^ n, pow_mem hb n⟩ : A) hcn
      have e : ((⟨b ^ n, pow_mem hb n⟩ : A) • (c * (a / b) ^ n) : K) = c * a ^ n := by
        show b ^ n * (c * (a / b) ^ n) = c * a ^ n
        rw [div_pow]
        field_simp
      rw [e] at this
      exact this
    have h2 : (c * a) ^ (n + 1) ∈ Desingularization.LogRegularModels.spanIn A T := by
      have := Submodule.smul_mem (span A T) (⟨c ^ n * a, mul_mem (pow_mem hc n) ha⟩ : A) h1
      have e : ((⟨c ^ n * a, mul_mem (pow_mem hc n) ha⟩ : A) • (c * a ^ n) : K) = (c * a) ^ (n + 1) := by
        show c ^ n * a * (c * a ^ n) = (c * a) ^ (n + 1)
        ring
      rw [e] at this
      exact this
    have hca : c * a ∈ Desingularization.LogRegularModels.radical A T := ⟨mul_mem hc ha, n + 1, h2⟩
    have hinv : (c * b)⁻¹ ∈ R := by
      rw [mul_inv]
      exact mul_mem hcU.2.2 hbU.2.2
    have := Submodule.smul_mem (span R (Desingularization.LogRegularModels.radical A T)) (⟨(c * b)⁻¹, hinv⟩ : R) (subset_span hca)
    have e : ((⟨(c * b)⁻¹, hinv⟩ : R) • (c * a) : K) = a / b := by
      show (c * b)⁻¹ * (c * a) = a / b
      field_simp
    rw [e] at this
    exact this
  · have hTR : T ⊆ R := fun x hx => hAR.1 (hT hx)
    have : Desingularization.LogRegularModels.radical A T ⊆ Desingularization.LogRegularModels.radical R T := fun x ⟨hxA, n, hn⟩ =>
      ⟨hAR.1 hxA, n, spanIn_subset_spanIn_of_le hAR.1 (subset_spanIn R T) hn⟩
    calc Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.radical A T) ⊆ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.radical R T) := spanIn_subset_spanIn_of_le le_rfl (this.trans (subset_spanIn _ _))
      _ = Desingularization.LogRegularModels.radical R T := spanIn_rad hTR

theorem rad_spanIn_eq_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) {T : Set K} (hT : T ⊆ A) :
    Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.radical A T) :=
  rad_spanIn_eq_of_isLocalizationOf (fun {_ _} => hB.span_loc (hB.spec_iff.1 hR).2) (hB.spec_iff.1 hR).2 hT

theorem exists_finite_generators_rad (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) {T : Set K} (hT : T ⊆ A)
    (hne : ∃ f ∈ T, f ≠ 0) : ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨S₀, hS₀, hfin, hspan⟩ := hB.fin_span (hB.chart hA).1 (rad_subset : Desingularization.LogRegularModels.radical A T ⊆ A)
  obtain ⟨f, hf, hf0⟩ := hne
  have hfr : f ∈ Desingularization.LogRegularModels.radical A T := spanIn_subset_rad hT (subset_spanIn _ _ hf)
  have hsub : insert f S₀ ⊆ Desingularization.LogRegularModels.radical A T := Set.insert_subset hfr hS₀
  have hS : Desingularization.LogRegularModels.spanIn A (insert f S₀) = Desingularization.LogRegularModels.spanIn A (Desingularization.LogRegularModels.radical A T) := by
    apply Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl (hsub.trans (subset_spanIn _ _)))
    rw [← hspan]
    exact spanIn_subset_spanIn_of_le le_rfl ((Set.subset_insert _ _).trans (subset_spanIn _ _))
  refine ⟨insert f S₀, hfin.insert f, hsub.trans rad_subset, ⟨f, Set.mem_insert _ _, hf0⟩, fun R hR => ?_⟩
  rw [rad_spanIn_eq_of_mem_spec hB hR hT, ← spanIn_spanIn_of_le (le_of_mem_spec hR) (Desingularization.LogRegularModels.radical A T), ← hS, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem coe_span_eq_spanIn (R : Subalgebra k K) (X : Set K) : (span R X : Set K) = Desingularization.LogRegularModels.spanIn R X := rfl

theorem mulIdeal_eq_spanIn_mul {R : Subalgebra k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} {S₁ S₂ : Set K} (h1 : I R = Desingularization.LogRegularModels.spanIn R S₁)
    (h2 : J R = Desingularization.LogRegularModels.spanIn R S₂) : mulIdeal I J R = Desingularization.LogRegularModels.spanIn R (S₁ * S₂) := by
  have e : mulIdeal I J R = (span R (mulIdeal I J R) : Set K) := by
    unfold mulIdeal Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
  rw [e, span_mulIdeal (le_refl R) I J, h1, h2]
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, Submodule.span_eq, span_mul_span]

theorem addIdeal_eq_spanIn_union {R : Subalgebra k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} {S₁ S₂ : Set K} (h1 : I R = Desingularization.LogRegularModels.spanIn R S₁)
    (h2 : J R = Desingularization.LogRegularModels.spanIn R S₂) : addIdeal I J R = Desingularization.LogRegularModels.spanIn R (S₁ ∪ S₂) := by
  unfold addIdeal
  rw [h1, h2]
  unfold Desingularization.LogRegularModels.spanIn
  rw [span_union, span_union, Submodule.span_eq, Submodule.span_eq]

theorem powIdeal_eq_spanIn_pow {R : Subalgebra k K} {I : Desingularization.LogRegularModels.IdealSheaf k K} {S₁ : Set K} (h1 : I R = Desingularization.LogRegularModels.spanIn R S₁) (n : ℕ) :
    powIdeal I n R = Desingularization.LogRegularModels.spanIn R (S₁ ^ n) := by
  unfold powIdeal
  rw [h1]
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, span_pow]

theorem isHomogeneous_of_mem_mul {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) {S₁ S₂ : Set K} (h1 : ∀ f ∈ S₁, IsHomogeneous G f) (h2 : ∀ f ∈ S₂, IsHomogeneous G f) :
    ∀ f ∈ S₁ * S₂, IsHomogeneous G f := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨l, hl⟩ := h1 a ha
  obtain ⟨l', hl'⟩ := h2 b hb
  exact ⟨l + l', G.mul l l' a b hl hl'⟩

theorem isHomogeneous_of_mem_pow {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) {S : Set K} (h : ∀ f ∈ S, IsHomogeneous G f) : ∀ n : ℕ, ∀ f ∈ S ^ n, IsHomogeneous G f := by
  intro n
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, Set.mem_one] at hf
    exact ⟨0, hf ▸ G.one⟩
  | succ n ih =>
    rw [pow_succ]
    exact isHomogeneous_of_mem_mul G ih h

theorem mul_subset_of_subset {A : Subalgebra k K} {S₁ S₂ : Set K} (h1 : S₁ ⊆ A) (h2 : S₂ ⊆ A) : S₁ * S₂ ⊆ A := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem (h1 ha) (h2 hb)

theorem pow_subset_of_subset {A : Subalgebra k K} {S : Set K} (h : S ⊆ A) : ∀ n : ℕ, S ^ n ⊆ A := by
  intro n
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, Set.mem_one] at hf
    exact hf ▸ one_mem _
  | succ n ih =>
    rw [pow_succ]
    exact mul_subset_of_subset ih h

end Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings
