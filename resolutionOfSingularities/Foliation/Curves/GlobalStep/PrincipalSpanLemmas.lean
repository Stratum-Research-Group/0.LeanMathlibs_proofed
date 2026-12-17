import Foliation.Curves.GlobalStep.ModelBlowupAndJoin

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Submodule GlobalStep
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem div_mem_span_image_div {O : Subalgebra k K} {I : Set K} (h : K) {x : K} (hx : x ∈ span O I) :
    x / h ∈ span O ((fun t => t / h) '' I) := by
  induction hx using span_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ a b => rw [add_div]; exact AddMemClass.add_mem a b
  | smul r x _ a =>
    have e : r • x / h = r • (x / h) := mul_div_assoc (r : K) x h
    rw [e]; exact smul_mem _ r a

theorem mul_mem_span_of_mem_span_image_div {O : Subalgebra k K} {I : Set K} {h : K} (h0 : h ≠ 0) {x : K}
    (hx : x ∈ span O ((fun t => t / h) '' I)) : x * h ∈ span O I := by
  induction hx using span_induction with
  | mem x hx => obtain ⟨t, ht, rfl⟩ := hx; rw [div_mul_cancel₀ t h0]; exact subset_span ht
  | zero => simp
  | add x y _ _ a b => rw [add_mul]; exact AddMemClass.add_mem a b
  | smul r x _ a =>
    have e : r • x * h = r • (x * h) := mul_assoc (r : K) x h
    rw [e]; exact smul_mem _ r a

theorem mem_span_of_subset_span_singleton_of_mem_icl (hIc : IntegralClosureProperties k) {y : Subalgebra k K} (yn : IsNormal y) {I : Set K} {h : K} (h0 : h ≠ 0)
    (hI : I ⊆ span y {h}) (hh : h ∈ Desingularization.LogRegularModels.integralClosureIdeal y I) : h ∈ span y I := by
  have sub : (fun t => t / h) '' I ⊆ y := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr⟩ := mem_span_singleton.1 (hI ht)
    rw [← hr]
    show (r : K) * h / h ∈ y
    rw [mul_div_assoc, div_self h0, _root_.mul_one]; exact r.2
  have one : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal y ((fun t => t / h) '' I) := hIc.val.2 fun O hO yO => by
    have := div_mem_span_image_div h ((hIc.val.1 hh) O hO yO)
    rwa [div_self h0] at this
  obtain ⟨-, n, hn⟩ := hIc.sub yn sub one
  rw [one_pow] at hn
  have := mul_mem_span_of_mem_span_image_div h0 hn
  rwa [_root_.one_mul] at this

theorem mem_span_of_mem_span_of_subalgebra_le {R S : Subalgebra k K} (h : R ≤ S) {A : Set K} {x : K} (hx : x ∈ span R A) : x ∈ span S A := by
  rw [← span_coe_span_of_le h A]; exact subset_span hx

theorem span_mul_eq_span_singleton_mul {y : Subalgebra k K} {A B : Set K} {a b : K} (ha : span y A = span y {a})
    (hb : span y B = span y {b}) : span y {f | ∃ x ∈ A, ∃ z ∈ B, f = x * z} = span y {a * b} := by
  have e : {f | ∃ x ∈ A, ∃ z ∈ B, f = x * z} = A * B := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [e, ← span_mul_span, ha, hb, span_mul_span, Set.singleton_mul_singleton]

theorem span_eq_span_singleton_of_dominates (hIc : IntegralClosureProperties k) {R y y1 : Subalgebra k K} (hRy1 : R ≤ y1) (d : Dominates y y1) (yn1 : IsNormal y1)
    {J1 J2 C : Set K} {j2 c0 g1 : K} (hj2 : j2 ∈ J2) (hc0 : c0 ∈ C) (h0 : j2 * c0 ≠ 0)
    (hsub : ∀ a ∈ J2, ∀ b ∈ C, a * b ∈ Desingularization.LogRegularModels.integralClosureIdeal R J1) (hy : span y J1 = span y {j2 * c0})
    (hy1 : span y1 J1 = span y1 {g1}) : span y1 J2 = span y1 {j2} := by
  have key : ∀ x ∈ Desingularization.LogRegularModels.integralClosureIdeal R J1, x ∈ span y1 {g1} := fun x hx => by
    have h1 := hIc.mono (R' := y1) (I' := J1) hRy1 (subset_integralClosureIdeal y1 J1) hx
    rw [← (hIc.span (R := y1) (I := J1)).2.1] at h1
    change x ∈ Desingularization.LogRegularModels.integralClosureIdeal y1 ((span y1 J1 : Submodule y1 K) : Set K) at h1
    rw [hy1] at h1
    change x ∈ Desingularization.LogRegularModels.integralClosureIdeal y1 (spanIn y1 {g1}) at h1
    rw [(hIc.span (R := y1) (I := {g1})).2.1, hIc.princ yn1] at h1
    exact h1
  obtain ⟨u, hu⟩ := mem_span_singleton.1 (key _ (hsub j2 hj2 c0 hc0))
  have g1y : g1 ∈ span y J1 := mem_span_of_mem_span_of_subalgebra_le d.1 (by rw [hy1]; exact mem_span_singleton_self g1)
  rw [hy] at g1y
  obtain ⟨r, hr⟩ := mem_span_singleton.1 g1y
  have hur : (u : K) * r = 1 := by
    have e1 : (u : K) * g1 = j2 * c0 := hu
    have e2 : (r : K) * (j2 * c0) = g1 := hr
    apply mul_right_cancel₀ h0
    rw [_root_.one_mul, mul_assoc, e2, e1]
  have u0 : (u : K) ≠ 0 := left_ne_zero_of_mul_eq_one hur
  have uy : IsUnitIn y1 u := by
    by_contra hn
    have := d.2 ⟨u.2, hn⟩
    exact this.2 ⟨d.1 u.2, u0, by rw [inv_eq_of_mul_eq_one_right hur]; exact r.2⟩
  have key' : ∀ x ∈ Desingularization.LogRegularModels.integralClosureIdeal R J1, x ∈ span y1 {j2 * c0} := fun x hx => by
    obtain ⟨s, hs⟩ := mem_span_singleton.1 (key x hx)
    refine mem_span_singleton.2 ⟨s * ⟨_, uy.2.2⟩, ?_⟩
    have e1 : (u : K) * g1 = j2 * c0 := hu
    have e : (s : K) * g1 = x := hs
    show (s : K) * (u : K)⁻¹ * (j2 * c0) = x
    rw [← e1, ← e]; field_simp
  have c00 : c0 ≠ 0 := right_ne_zero_of_mul h0
  apply le_antisymm _ (span_mono (Set.singleton_subset_iff.2 hj2))
  rw [span_le]
  intro a ha
  obtain ⟨s, hs⟩ := mem_span_singleton.1 (key' _ (hsub a ha c0 hc0))
  refine mem_span_singleton.2 ⟨s, ?_⟩
  have e : (s : K) * (j2 * c0) = a * c0 := hs
  show (s : K) * j2 = a
  apply mul_right_cancel₀ c00
  rw [mul_assoc, e]

end Foliation.Curves.GlobalStep
