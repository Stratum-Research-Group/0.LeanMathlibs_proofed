import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem exists_mul_eq_of_mem_localizationAt (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) {f : K} (hf : f ∈ localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ f * (s : K) = a := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  unfold localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by
        have : b = 0 := Subtype.ext h
        rw [this]; exact p.zero_mem)
      exact ⟨1, b, hb, by rw [inv_mul_cancel₀ hb0]; simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k A r, 1, h1, by simp⟩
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

theorem isUnitIn_localizationAt (A : Subalgebra k K) (p : Ideal A) {s : A} (hs : s ∉ p) : IsUnitIn (localizationAt A p) (s : K) := by
  refine ⟨le_localizationAt A p s.2, fun h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem), Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization
