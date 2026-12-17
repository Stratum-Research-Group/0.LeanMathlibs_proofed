import Mathlib

namespace Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem pow_mem_span_image_pow (p : ℕ) [Fact p.Prime] [CharP E p] (T : Set E) {w : E}
    (hw : w ∈ Submodule.span F T) : w ^ p ∈ Submodule.span F ((· ^ p) '' T) := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [zero_pow (Fact.out : p.Prime).ne_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_pow_char]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

theorem mem_span_range_pow_pow_of_mem_span_range_pow (p : ℕ) [Fact p.Prime] [CharP E p]
    (h : ∀ y : E, y ∈ Submodule.span F (Set.range fun w : E => w ^ p)) (k : ℕ) :
    ∀ y : E, y ∈ Submodule.span F (Set.range fun w : E => w ^ (p ^ k)) := by
  induction k with
  | zero => intro y; exact Submodule.subset_span ⟨y, by simp⟩
  | succ k ih =>
    intro y
    have hle : Submodule.span F (Set.range fun w : E => w ^ p) ≤
        Submodule.span F (Set.range fun w : E => w ^ (p ^ (k + 1))) := by
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      have := pow_mem_span_image_pow p _ (ih w)
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, by simp only; rw [pow_succ, pow_mul]⟩
    exact hle (h y)

theorem isSeparable_of_mem_span_range_pow (p : ℕ) [Fact p.Prime] [CharP E p] [FiniteDimensional F E]
    (h : ∀ y : E, y ∈ Submodule.span F (Set.range fun w : E => w ^ p)) :
    Algebra.IsSeparable F E := by
  set S := separableClosure F E
  haveI : FiniteDimensional S E := Module.Finite.of_restrictScalars_finite F S E
  haveI : ExpChar S p := IntermediateField.expChar' (p := p) S
  set N := IsPurelyInseparable.exponent S E
  rw [← separableClosure.eq_top_iff, eq_top_iff]
  intro y _
  have hy := mem_span_range_pow_pow_of_mem_span_range_pow p h N y
  have hle : Submodule.span F (Set.range fun w : E => w ^ (p ^ N)) ≤
      S.toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    obtain ⟨t, ht⟩ := IsPurelyInseparable.exponent_def' S p w
    show w ^ p ^ N ∈ S
    rw [← ht]; exact t.2
  exact hle hy

end Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions
