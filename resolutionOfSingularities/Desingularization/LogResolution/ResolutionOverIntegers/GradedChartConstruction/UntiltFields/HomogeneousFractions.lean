import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace HomogeneousFraction

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem exists_mul_eq_of_mem_localizationAt (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) {f : K} (hf : f ∈ localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ f * (s : K) = a := by
  unfold localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by
        have : b = 0 := Subtype.ext h
        rw [this]; exact p.zero_mem)
      exact ⟨1, b, hb, by rw [inv_mul_cancel₀ hb0]; simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k A r, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, hxs⟩ := hx
    obtain ⟨b, t, ht, hyt⟩ := hy
    refine ⟨a * t + b * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hxs, ← hyt]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, hxs⟩ := hx
    obtain ⟨b, t, ht, hyt⟩ := hy
    refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hxs, ← hyt]; ring

theorem isUnitIn_localizationAt_of_not_mem (A : Subalgebra k K) (p : Ideal A) {s : A} (hs : s ∉ p) : IsUnitIn (localizationAt A p) (s : K) := by
  refine ⟨le_localizationAt A p s.2, fun h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem), Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩
end

theorem eq_zero_of_sum_eq_zero_of_iSupIndep {ι R M : Type*} [DecidableEq ι] [Ring R] [AddCommGroup M] [Module R M]
    {P : ι → Submodule R M} (hP : iSupIndep P) (F : Finset ι) (d : ι → M) (hd : ∀ i, d i ∈ P i)
    (hs : ∑ i ∈ F, d i = 0) {i0 : ι} (hi : i0 ∈ F) : d i0 = 0 := by
  have h1 : d i0 = -∑ i ∈ F.erase i0, d i := by
    rw [← Finset.add_sum_erase F d hi] at hs; exact eq_neg_of_add_eq_zero_left hs
  have h2 : -∑ i ∈ F.erase i0, d i ∈ ⨆ (j) (_ : j ≠ i0), P j := by
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi' => ?_)
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hi') (hd i))
  exact (Submodule.disjoint_def.mp (iSupIndep_def.mp hP i0)) _ (hd i0) (by rw [h1]; exact h2)

end HomogeneousFraction

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness
