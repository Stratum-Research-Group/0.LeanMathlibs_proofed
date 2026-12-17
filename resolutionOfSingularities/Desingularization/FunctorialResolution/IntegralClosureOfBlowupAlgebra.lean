import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes

noncomputable section

def integralClosureOfBlowupAlgebra {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (X G : Set K) (g : K) : Subalgebra A K :=
  (integralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) K).restrictScalars A

end

end Desingularization.FunctorialResolution
