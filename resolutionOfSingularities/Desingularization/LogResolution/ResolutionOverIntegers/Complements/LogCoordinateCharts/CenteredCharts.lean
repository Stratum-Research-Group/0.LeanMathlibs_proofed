import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ChartAlgEquiv
variable {Λ : Type u} [CommRing Λ]

theorem le_localizationAt {K : Type u} [Field K] [Algebra Λ K] (A : Subalgebra Λ K) (q : Ideal A) : A ≤ localizationAt A q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

end ChartAlgEquiv

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
