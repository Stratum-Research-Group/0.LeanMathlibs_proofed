import Foliation.Compat.Algebra.ModelNormalizedBlowupComposition
namespace Foliation.Compat.Algebra.HasNormalizedBlowupModelProperties
open Desingularization.LogRegularModels Torification Patching Desingularization.SemistableReduction.BirationalAlgebra Algebra Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

private theorem mem_span_singleton_iff_exists_mul {y : Subalgebra k K} {g x : K} :
    x ∈ span y {g} ↔ ∃ c ∈ y, x = c * g := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

private theorem div_eq_mulRight_inv (O : Subalgebra k K) (h : K) :
    (fun t : K => t / h) = ⇑(LinearMap.mulRight O h⁻¹) := by
  funext t
  simp [div_eq_mul_inv]

theorem div_mem_span_image_div {O : Subalgebra k K} {I : Set K} (h : K) {x : K} (hx : x ∈ span O I) :
    x / h ∈ span O ((fun t => t / h) '' I) := by
  rw [div_eq_mulRight_inv O h, Submodule.span_image, div_eq_mul_inv]
  exact Submodule.mem_map_of_mem (f := LinearMap.mulRight O h⁻¹) hx

theorem mul_mem_span_of_mem_span_image_div {O : Subalgebra k K} {I : Set K} {h : K} (h0 : h ≠ 0) {x : K}
    (hx : x ∈ span O ((fun t => t / h) '' I)) : x * h ∈ span O I := by
  rw [div_eq_mulRight_inv O h, Submodule.span_image] at hx
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hx
  simpa [mul_assoc, h0] using hz

theorem mem_span_of_subset_span_singleton_of_mem_integralClosure (hIc : IntegralClosureProperties k) {y : Subalgebra k K} (yn : IsNormal y) {I : Set K} {h : K} (h0 : h ≠ 0)
    (hI : I ⊆ span y {h}) (hh : h ∈ Desingularization.LogRegularModels.integralClosureIdeal y I) : h ∈ span y I := by
  have hI' : ((fun t => t / h) '' I) ⊆ (y : Set K) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_span_singleton_iff_exists_mul.1 (hI ht)
    show c * h / h ∈ y
    rw [mul_div_cancel_right₀ c h0]
    exact hc
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal y
      ((fun t => t / h) '' I) := by
    refine hIc.val.2 ?_
    intro O hO hyO
    have h2 : h ∈ span O I := hIc.val.1 hh O hO hyO
    have h3 := div_mem_span_image_div h h2
    rw [div_self h0] at h3
    exact h3
  obtain ⟨-, n, hn⟩ := hIc.sub yn hI' h1
  rw [one_pow] at hn
  have h4 := mul_mem_span_of_mem_span_image_div (O := y) (I := I) h0 hn
  rwa [_root_.one_mul] at h4

theorem mem_span_of_le {R S : Subalgebra k K} (h : R ≤ S) {A : Set K} {x : K} (hx : x ∈ span R A) : x ∈ span S A := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a z _ hz => exact Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : S) hz

theorem span_mul_eq_span_singleton_mul {y : Subalgebra k K} {A B : Set K} {a b : K} (ha : span y A = span y {a})
    (hb : span y B = span y {b}) : span y {f | ∃ x ∈ A, ∃ z ∈ B, f = x * z} = span y {a * b} := by
  have e : {f | ∃ x ∈ A, ∃ z ∈ B, f = x * z} = A * B := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, rfl⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, rfl⟩
  rw [e, ← Submodule.span_mul_span, ha, hb, Submodule.span_mul_span, Set.singleton_mul_singleton]

theorem span_eq_span_singleton_of_dominates_of_mul_mem_integralClosure (hIc : IntegralClosureProperties k) {R y y1 : Subalgebra k K} (hRy1 : R ≤ y1) (d : Dominates y y1) (yn1 : IsNormal y1)
    {J1 J2 C : Set K} {j2 c0 g1 : K} (hj2 : j2 ∈ J2) (hc0 : c0 ∈ C) (h0 : j2 * c0 ≠ 0)
    (hsub : ∀ a ∈ J2, ∀ b ∈ C, a * b ∈ Desingularization.LogRegularModels.integralClosureIdeal R J1) (hy : span y J1 = span y {j2 * c0})
    (hy1 : span y1 J1 = span y1 {g1}) : span y1 J2 = span y1 {j2} := by
  obtain ⟨dle, dnu⟩ := d
  have hc00 : c0 ≠ 0 := right_ne_zero_of_mul h0
  have hcl : Desingularization.LogRegularModels.integralClosureIdeal y1 J1 =
      spanIn y1 {g1} := by
    have e : spanIn y1 J1 =
        spanIn y1 {g1} := by
      unfold spanIn
      rw [hy1]
    rw [← (hIc.span (R := y1) (I := J1)).2.1, e, (hIc.span (R := y1) (I := {g1})).2.1,
      hIc.princ yn1]
  have hg : ∀ a ∈ J2, ∀ b ∈ C, a * b ∈ span y1 {g1} := by
    intro a ha b hb
    have h1 : a * b ∈ Desingularization.LogRegularModels.integralClosureIdeal y1 J1 :=
      hIc.mono hRy1 (fun t ht => (hIc.span (R := y1) (I := J1)).2.2.1 (Submodule.subset_span ht))
        (hsub a ha b hb)
    rw [hcl] at h1
    exact h1
  obtain ⟨s, hs, hsg⟩ := mem_span_singleton_iff_exists_mul.1 (hg j2 hj2 c0 hc0)
  have hg1 : g1 ∈ span y {j2 * c0} := by
    have h5 : g1 ∈ span y1 {g1} := Submodule.mem_span_singleton_self g1
    rw [← hy1] at h5
    rw [← hy]
    exact mem_span_of_le dle h5
  obtain ⟨u, hu, hug⟩ := mem_span_singleton_iff_exists_mul.1 hg1
  have hsu : s * u = 1 := by
    have h6 : (s * u) * (j2 * c0) = 1 * (j2 * c0) := by
      rw [_root_.one_mul, mul_assoc, ← hug, ← hsg]
    exact mul_right_cancel₀ h0 h6
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hsu
  have hsinv : u = s⁻¹ := eq_inv_of_mul_eq_one_right hsu
  have hsinv1 : s⁻¹ ∈ y1 := by
    by_contra hn
    have hnu : s ∈ nonUnits y1 :=
      ⟨hs, fun hU => hn hU.2.2⟩
    have h7 := dnu hnu
    exact h7.2 ⟨dle hs, hs0, hsinv ▸ hu⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro a ha
    obtain ⟨r, hr, hra⟩ := mem_span_singleton_iff_exists_mul.1 (hg a ha c0 hc0)
    refine mem_span_singleton_iff_exists_mul.2 ⟨r * s⁻¹, Subalgebra.mul_mem _ hr hsinv1, ?_⟩
    have ea : a = r * g1 / c0 := by rw [← hra, mul_div_cancel_right₀ _ hc00]
    have ej : j2 = s * g1 / c0 := by rw [← hsg, mul_div_cancel_right₀ _ hc00]
    rw [ea, ej]
    field_simp
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span hj2

end Foliation.Compat.Algebra.HasNormalizedBlowupModelProperties
