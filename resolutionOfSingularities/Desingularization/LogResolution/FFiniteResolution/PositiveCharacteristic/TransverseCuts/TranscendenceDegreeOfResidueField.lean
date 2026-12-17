import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResidueMapExistence
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isFractionRing_of_isFractionSubalgebra (A : Subalgebra k K) (hA : IsFractionSubalgebra A) : IsFractionRing A K := by
  refine IsFractionRing.of_field A K fun z => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hA z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut
