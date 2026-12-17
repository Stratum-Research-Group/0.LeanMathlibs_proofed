import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PreimageInNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable {Λ : Type u} [CommRing Λ]

theorem spanIn_singleton_eq_of_mul_eq {L : Type u} [Field L] [Algebra Λ L] {R : Subalgebra Λ L} {x y c d : L} (hc : c ∈ R) (hd : d ∈ R)
    (hx : x = c * y) (hy : y = d * x) : spanIn R {x} = spanIn R {y} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨⟨c, hc⟩, by rw [hx]; rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨⟨d, hd⟩, by rw [hy]; rfl⟩

theorem exists_mul_of_mem_spanIn_singleton {L : Type u} [Field L] [Algebra Λ L] {R : Subalgebra Λ L} {x y : L} (h : x ∈ spanIn R {y}) :
    ∃ a ∈ R, x = a * y := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  exact ⟨a, a.2, ha.symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
