import Desingularization.LogResolution.ThickLocalUniformization.CompletionImageClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Henselization.HenselizationOverGround
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [Algebra k Ω]

theorem localHenselizationOver_eq (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (B : Subalgebra k Ω) : localHenselizationOver κ w B = henselValues κ (centerSubring w B) := by
  unfold localHenselizationOver henselValues
  split_ifs with h
  · ext x; exact ⟨fun hx => ⟨h, hx⟩, fun ⟨_, hx⟩ => hx⟩
  · ext x; exact ⟨fun hx => hx.elim, fun ⟨h', _⟩ => (h h').elim⟩

theorem mem_centerSubring_iff (w : Valuation Ω ℝ≥0) (B : Subalgebra k Ω) (x : Ω) : x ∈ centerSubring w B ↔ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  refine ⟨fun hx => ?_, fun hx => Subring.subset_closure hx⟩
  induction hx using Subring.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, B.zero_mem, 1, B.one_mem, map_one w, by simp⟩
  | one => exact ⟨1, B.one_mem, 1, B.one_mem, map_one w, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
    obtain ⟨g', hg', h', hh', h1', rfl⟩ := hy
    have n0 : h ≠ 0 := by rintro rfl; simp at h1
    have n1 : h' ≠ 0 := by rintro rfl; simp at h1'
    exact ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by rw [map_mul, h1, h1', one_mul], div_add_div _ _ n0 n1⟩
  | neg x _ hx =>
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
    exact ⟨-g, neg_mem hg, h, hh, h1, by rw [neg_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
    obtain ⟨g', hg', h', hh', h1', rfl⟩ := hy
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by rw [map_mul, h1, h1', one_mul], div_mul_div_comm _ _ _ _⟩

theorem isValuationLocal_centerSubring (w : Valuation Ω ℝ≥0) (hw : ∀ x, (w x : ℝ) = ‖x‖) (B : Subalgebra k Ω) (hB : ∀ x ∈ B, ‖x‖ ≤ 1) :
    IsValuationLocal (centerSubring w B) := by
  have h1 : ∀ x, w x = 1 ↔ ‖x‖ = 1 := fun x => by rw [← hw]; exact_mod_cast Iff.rfl
  refine ⟨fun x hx => ?_, fun x hx hn => ?_⟩
  · obtain ⟨g, hg, h, -, hh, rfl⟩ := (mem_centerSubring_iff w B x).1 hx
    rw [norm_div, (h1 h).1 hh, div_one]; exact hB g hg
  · obtain ⟨g, hg, h, hh', hh, rfl⟩ := (mem_centerSubring_iff w B x).1 hx
    rw [norm_div, (h1 h).1 hh, div_one] at hn
    exact (mem_centerSubring_iff w B _).2 ⟨h, hh', g, hg, (h1 g).2 hn, by rw [inv_div]⟩

theorem centerSubring_mono (w : Valuation Ω ℝ≥0) {B B' : Subalgebra k Ω} (h : B ≤ B') : centerSubring w B ≤ centerSubring w B' :=
  Subring.closure_mono fun _ ⟨g, hg, d, hd, h1, e⟩ => ⟨g, h hg, d, h hd, h1, e⟩

end Desingularization.LogResolution.ThickLocalUniformization.henselValues
