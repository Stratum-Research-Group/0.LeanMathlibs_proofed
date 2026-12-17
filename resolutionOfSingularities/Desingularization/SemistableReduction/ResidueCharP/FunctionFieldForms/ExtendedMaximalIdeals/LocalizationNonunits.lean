import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {vk : Valuation kk ℝ≥0} {F : Type u} [Field F] [Algebra kk F]

theorem exists_mul_eq_of_mem_localizationAt {A : Subalgebra vk.integer F} {q : Ideal A} (hq : q.IsPrime) {x : F}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q) : ∃ a b : A, b ∉ q ∧ x * b = a := by
  have h1 : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).1 hq.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · have hb0 : (b : F) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact q.zero_mem)
      exact ⟨1, b, hb, by simp [hb0]⟩
  | algebraMap r => exact ⟨algebraMap _ A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, h⟩ := hx
    obtain ⟨a', b', hb', h'⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun hm => (hq.mem_or_mem hm).elim hb hb', ?_⟩
    push_cast; rw [← h, ← h']; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, h⟩ := hx
    obtain ⟨a', b', hb', h'⟩ := hy
    refine ⟨a * a', b * b', fun hm => (hq.mem_or_mem hm).elim hb hb', ?_⟩
    push_cast; rw [← h, ← h']; ring

theorem mem_localizationAt_of_mem {A : Subalgebra vk.integer F} (q : Ideal A) {x : F} (hx : x ∈ A) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q :=
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt {A : Subalgebra vk.integer F} {q : Ideal A} {b : A} (hb : b ∉ q) :
    (b : F)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem mem_nonunitsIn_localizationAt_of_mul_mem {A : Subalgebra vk.integer F} {q : Ideal A} (hq : q.IsPrime) {x : F}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q) {a b : A} (hb : b ∉ q) (ha : a ∈ q) (h : x * b = a) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q) := by
  refine ⟨hx, fun ⟨_, hx0, hi⟩ => ?_⟩
  obtain ⟨a'', b'', hb'', h''⟩ := exists_mul_eq_of_mem_localizationAt hq hi
  have : a * a'' = b * b'' := Subtype.ext (by
    push_cast; rw [← h, ← h'']; field_simp)
  exact (hq.mem_or_mem (this ▸ q.mul_mem_right a'' ha)).elim hb hb''

theorem exists_mul_mem_of_mem_nonunitsIn_localizationAt {A : Subalgebra vk.integer F} {q : Ideal A} (hq : q.IsPrime) {x : F}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q)) : ∃ a b : A, b ∉ q ∧ a ∈ q ∧ x * b = a := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt hq hx.1
  refine ⟨a, b, hb, ?_, h⟩
  by_contra ha
  apply hx.2
  have hb0 : (b : F) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (by rw [show a = 0 from Subtype.ext (by rw [← h]; simp)]; exact q.zero_mem)
  refine ⟨hx.1, hx0, ?_⟩
  have : x⁻¹ = (b : F) * (a : F)⁻¹ := by rw [← h]; field_simp
  rw [this]
  exact Subalgebra.mul_mem _ (mem_localizationAt_of_mem q b.2) (inv_mem_localizationAt ha)

theorem add_mem_nonunitsIn_localizationAt {A : Subalgebra vk.integer F} {q : Ideal A} (hq : q.IsPrime) :
    ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q), ∀ y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q),
      x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q) := by
  intro x hx y hy
  obtain ⟨a, b, hb, ha, h⟩ := exists_mul_mem_of_mem_nonunitsIn_localizationAt hq hx
  obtain ⟨a', b', hb', ha', h'⟩ := exists_mul_mem_of_mem_nonunitsIn_localizationAt hq hy
  refine mem_nonunitsIn_localizationAt_of_mul_mem hq (Subalgebra.add_mem _ hx.1 hy.1) (a := a * b' + a' * b) (b := b * b')
    (fun hm => (hq.mem_or_mem hm).elim hb hb')
    (q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ ha')) ?_
  push_cast; rw [← h, ← h']; ring
end

end Desingularization.SemistableReduction.LevelIdeals
