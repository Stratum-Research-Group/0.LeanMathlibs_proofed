import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanInAndPointValues
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace EquivariantDescent
section
variable {k K'' : Type u} [CommRing k] [Field K''] [Algebra k K'']

theorem spanIn_subset_radicalIn {R : Subalgebra k K''} {S : Set K''} {m : K''} (hm : m ∈ R)
    (hS : ∀ s ∈ S, s ∈ R ∧ ∃ n : ℕ, s ^ n ∈ spanIn R {m}) : spanIn R S ⊆ radicalIn R {m} := by
  classical
  let J : Ideal R := Ideal.span {⟨m, hm⟩}
  have key : ∀ x : R, (x : K'') ∈ spanIn R {m} ↔ x ∈ J := by
    intro x
    simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton, J]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext (by rw [← ha]; rfl)⟩
    · rintro ⟨a, ha⟩; exact ⟨a, by rw [← ha]; rfl⟩
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  have : ∃ hfR : f ∈ R, (⟨f, hfR⟩ : R) ∈ J.radical := by
    induction hf' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨hxR, n, hn⟩ := hS x hx
      exact ⟨hxR, n, (key _).1 (by simpa using hn)⟩
    | zero => exact ⟨R.zero_mem, J.radical.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨R.add_mem hx1 hy1, J.radical.add_mem hx2 hy2⟩
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨R.mul_mem a.2 hx1, J.radical.mul_mem_left a hx2⟩
  obtain ⟨hfR, n, hn⟩ := this
  refine ⟨hfR, n, ?_⟩
  have := (key (⟨f, hfR⟩ ^ n)).2 hn
  simpa using this

end
end EquivariantDescent

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
