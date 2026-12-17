import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.AdjoinSpan
section

variable {k : Type*} [Field k]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.subalgebra_smul_eq_mul {A : Type*} [CommRing A] [Algebra k A] (S : Subalgebra k A) (b : S) (y : A) :
    b • y = (b : A) * y := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.pow_mul_mem_of_le {L : Type*} [CommRing L] [Algebra k L] (R : Subalgebra k L) {s x : L} (hs : s ∈ R)
    {N₀ N : ℕ} (h : s ^ N₀ * x ∈ R) (hN : N₀ ≤ N) : s ^ N * x ∈ R := by
  have e : s ^ N * x = s ^ (N - N₀) * (s ^ N₀ * x) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hN]
  rw [e]
  exact R.mul_mem (R.pow_mem hs _) h

variable {L L' : Type*} [CommRing L] [CommRing L'] [Algebra k L] [Algebra k L']

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.mem_span_image_of_mem_adjoin (Ψ : L →+* L') (Ψf : L → L') (X : Subalgebra k L) (R' : Subalgebra k L')
    (S : Set L') (hΨf : ∀ x ∈ X, Ψf x = Ψ x) (hS : S ⊆ R') {x' : L'}
    (hx : x' ∈ Algebra.adjoin k (Ψf '' (X : Set L) ∪ S)) :
    x' ∈ Submodule.span R' (Ψ '' (X : Set L)) := by
  have one : (1 : L') ∈ Submodule.span R' (Ψ '' (X : Set L)) :=
    Submodule.subset_span ⟨1, X.one_mem, map_one Ψ⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine hx.elim (fun h => ?_) (fun h => ?_)
    · refine h.elim fun a ha => ?_
      rw [← ha.2, hΨf a ha.1]
      exact Submodule.subset_span ⟨a, ha.1, rfl⟩
    · have h1 := Submodule.smul_mem _ (⟨x, hS h⟩ : R') one
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.subalgebra_smul_eq_mul, mul_one] at h1
      exact h1
  | algebraMap c =>
    have h1 := Submodule.smul_mem _ (algebraMap k R' c) one
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.subalgebra_smul_eq_mul, mul_one] at h1
    exact h1
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    intro w hw
    have h' := Set.mem_mul.mp hw
    refine h'.elim fun a ha => ha.2.elim fun b hb => ?_
    refine ha.1.elim fun a0 ha0 => hb.1.elim fun b0 hb0 => ?_
    exact ⟨a0 * b0, X.mul_mem ha0.1 hb0.1, by rw [map_mul, ha0.2, hb0.2, hb.2]⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.AdjoinSpan
