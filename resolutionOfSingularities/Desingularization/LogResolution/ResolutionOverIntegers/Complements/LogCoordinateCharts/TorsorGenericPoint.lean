import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace LocalizationAtGenerator
variable {Λ : Type u} [CommRing Λ]

structure TorsorGenericPoint (D : DivisorData Λ) where
  ξ : Subalgebra Λ D.Hp.K
  ξmem : ξ ∈ D.Hp.F.X
  ξoff : (1 : D.Hp.K) ∈ D.Hp.F.π ξ
  ξover : comapBase (K := D.H.K) ξ = D.xm.η
  ξT : IsUnitIn ξ D.Tp
  ξgen : nonUnitsIn ξ = spanIn ξ ((algebraMap D.H.K D.Hp.K) '' nonUnitsIn D.xm.η)

end LocalizationAtGenerator

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
