import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseSupplement
section
open Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_adjoinInv_iff {A : Subalgebra k K} {S : Set K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A S := by
  constructor
  · intro hx
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at *
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨0, by simpa using subset_span hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [e]
      exact add_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mul_mem_submodule_of_mem (pow_mem hf _) hn) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mul_mem_submodule_of_mem (pow_mem hf _) hm)
    | smul r x _ a =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨l, hl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff hf h0).1 r.2
      refine ⟨l + n, ?_⟩
      show f ^ (l + n) * ((r : K) * x) ∈ _
      have e : f ^ (l + n) * ((r : K) * x) = (f ^ l * r) * (f ^ n * x) := by ring
      rw [e]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mul_mem_submodule_of_mem hl hn
  · rintro ⟨n, hn⟩
    have e : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mul_mem_submodule_of_mem (pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.inv_mem_adjoinInv A f) _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.spanIn_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv A f) S hn)

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseSupplement
