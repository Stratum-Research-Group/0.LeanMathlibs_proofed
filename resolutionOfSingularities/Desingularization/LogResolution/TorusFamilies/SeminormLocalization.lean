import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
namespace Desingularization.LogResolution.Torification.GaussSeminormLocalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (b : A) (hb : b ∉ p) : (b : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]; exact p.zero_mem

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ Desingularization.LogRegularModels.localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = (a : K) / b := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  constructor
  · intro hx
    unfold Desingularization.LogRegularModels.localizationAt at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap c => exact ⟨algebraMap k A c, 1, h1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      rw [div_add_div _ _ (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hb')]
      push_cast; ring
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      rw [div_mul_div_comm]; push_cast; rfl
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt A p).mul_mem (le_localizationAt A p a.2) (inv_mem_localizationAt b hb)

theorem isUnitIn_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (f : A) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) f ↔ f ∉ p := by
  constructor
  · rintro ⟨-, hf0, hfi⟩ hfp
    obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hp).1 hfi
    have hb0 := coe_ne_zero_of_not_mem hb
    have : ((f * a : A) : K) = b := by
      push_cast
      have h2 : (f : K) * (f : K)⁻¹ = 1 := mul_inv_cancel₀ hf0
      rw [hab] at h2
      field_simp at h2
      linear_combination h2
    have : f * a = b := Subtype.ext this
    exact hb (this ▸ p.mul_mem_right a hfp)
  · intro hf
    exact ⟨le_localizationAt A p f.2, coe_ne_zero_of_not_mem hf, inv_mem_localizationAt f hf⟩
end Desingularization.LogResolution.Torification.GaussSeminormLocalization
