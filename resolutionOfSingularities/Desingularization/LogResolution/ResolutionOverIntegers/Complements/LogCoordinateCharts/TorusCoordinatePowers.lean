import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormsZeroLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionInvertibility
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorStrictNormalCrossings
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
universe u
variable {Λ : Type u} [CommRing Λ]

theorem spanIn_singleton_eq_of_div_mem {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {a b : K} (h1 : a / b ∈ R)
    (h2 : b / a ∈ R) (ha : a ≠ 0) (hb : b ≠ 0) : spanIn R {a} = spanIn R {b} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨a / b, h1⟩, ?_⟩
    show a / b * b = a
    field_simp
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨b / a, h2⟩, ?_⟩
    show b / a * a = b
    field_simp

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
