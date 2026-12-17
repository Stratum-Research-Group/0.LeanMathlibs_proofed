import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ChartUnitsSpan
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

lemma mem_spanIn_singleton_trans {R : Subalgebra k K} {a b c : K} (h1 : a ∈ spanIn R {b}) (h2 : b ∈ spanIn R {c}) :
    a ∈ spanIn R {c} := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 h1
  obtain ⟨s, hs, rfl⟩ := mem_spanIn_singleton_iff.1 h2
  exact mem_spanIn_singleton_iff.2 ⟨r * s, mul_mem hr hs, by ring⟩

lemma pow_mem_spanIn_singleton_pow {R : Subalgebra k K} {a b : K} (h : a ∈ spanIn R {b}) (n : ℕ) : a ^ n ∈ spanIn R {b ^ n} := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 h
  exact mem_spanIn_singleton_iff.2 ⟨r ^ n, pow_mem hr n, by ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
