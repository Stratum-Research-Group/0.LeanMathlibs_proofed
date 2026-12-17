import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def sectionValue {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : BoundaryZariskiChart p π U) (s : c.S) : K' :=
  algebraMap K K' ((c.σ s : c.A) : K)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
