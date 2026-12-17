import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictDivisors

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn (R : Subalgebra k K) (T : Set K) : spanIn R (spanIn R T) = spanIn R T := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x z : K} : z ∈ spanIn R {x} ↔ ∃ r ∈ R, z = r * x := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictDivisors
