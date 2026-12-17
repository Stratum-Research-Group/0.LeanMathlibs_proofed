import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
universe u

section

section
variable {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem {x : A} {n : ℤ} (hx : x ∈ 𝒜 n) (m : ℤ) :
    GradedRing.proj 𝒜 m x = if n = m then x else 0 := by
  rw [GradedRing.proj_apply]
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same 𝒜 hx
  · exact DirectSum.decompose_of_mem_ne 𝒜 hx h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem (x : A) (m : ℤ) : GradedRing.proj 𝒜 m x ∈ 𝒜 m := by
  rw [GradedRing.proj_apply]; exact (DirectSum.decompose 𝒜 x m).2

open scoped Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj (x : A) : ∑ i ∈ (DirectSum.decompose 𝒜 x).support, GradedRing.proj 𝒜 i x = x := by
  classical
  simp only [GradedRing.proj_apply]; exact DirectSum.sum_support_decompose 𝒜 x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_map {B : Type u} [CommRing B] (ℬ : ℤ → AddSubgroup B) [GradedRing ℬ] (φ : A →+* B)
    (hφ : ∀ j, ∀ x ∈ 𝒜 j, φ x ∈ ℬ j) (x : A) (m : ℤ) :
    GradedRing.proj ℬ m (φ x) = φ (GradedRing.proj 𝒜 m x) := by
  classical
  conv_lhs => rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj 𝒜 x, map_sum, map_sum]
  rw [Finset.sum_congr rfl (fun j _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem ℬ (hφ j _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 x j)) m), Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have : GradedRing.proj 𝒜 m x = 0 := by
      rw [GradedRing.proj_apply]
      simpa [DFinsupp.mem_support_iff] using h
    rw [this, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_left {a : A} {i : ℤ} (ha : a ∈ 𝒜 i) (b : A) (m : ℤ) :
    GradedRing.proj 𝒜 m (a * b) = a * GradedRing.proj 𝒜 (m - i) b := by
  rw [GradedRing.proj_apply, GradedRing.proj_apply]
  have := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (j := m - i) (b := b) ha
  rwa [add_sub_cancel] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_right {b : A} {j : ℤ} (hb : b ∈ 𝒜 j) (a : A) (m : ℤ) :
    GradedRing.proj 𝒜 m (a * b) = GradedRing.proj 𝒜 (m - j) a * b := by
  rw [mul_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_left 𝒜 hb, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem_ideal (J : Ideal A) (hJ : J ≤ Ideal.span {s | s ∈ J ∧ ∃ l : ℤ, s ∈ 𝒜 l}) {k : A}
    (hk : k ∈ J) (m : ℤ) : GradedRing.proj 𝒜 m k ∈ J := by
  classical
  have hk' := hJ hk
  clear hk
  revert m
  induction hk' using Submodule.span_induction with
  | mem x hx =>
    intro m
    obtain ⟨hxJ, l, hxl⟩ := hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 hxl]
    split_ifs
    · exact hxJ
    · exact J.zero_mem
  | zero => intro m; simp
  | add x y _ _ hx hy => intro m; rw [map_add]; exact J.add_mem (hx m) (hy m)
  | smul r x _ hx =>
    intro m
    rw [smul_eq_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj 𝒜 r, Finset.sum_mul, map_sum]
    refine J.sum_mem fun i _ => ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_left 𝒜 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 r i)]
    exact J.mul_mem_left _ (hx _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem_closure (G : Set A) (hG : ∀ x ∈ G, ∀ m, GradedRing.proj 𝒜 m x ∈ Subring.closure G) {x : A}
    (hx : x ∈ Subring.closure G) (m : ℤ) : GradedRing.proj 𝒜 m x ∈ Subring.closure G := by
  classical
  revert m
  induction hx using Subring.closure_induction with
  | mem x hx => exact hG x hx
  | zero => intro m; simp
  | one =>
    intro m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 SetLike.GradedOne.one_mem]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  | add x y _ _ hx hy => intro m; rw [map_add]; exact add_mem (hx m) (hy m)
  | neg x _ hx => intro m; rw [map_neg]; exact neg_mem (hx m)
  | mul x y _ _ hx hy =>
    intro m
    have e : x * y = ∑ i ∈ (DirectSum.decompose 𝒜 x).support, ∑ j ∈ (DirectSum.decompose 𝒜 y).support,
        GradedRing.proj 𝒜 i x * GradedRing.proj 𝒜 j y := by
      rw [← Finset.sum_mul_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj]
    rw [e, map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [map_sum]
    refine Subring.sum_mem _ fun j _ => ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 (SetLike.mul_mem_graded (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 x i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 y j))]
    split_ifs
    · exact Subring.mul_mem _ (hx i) (hy j)
    · exact Subring.zero_mem _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
