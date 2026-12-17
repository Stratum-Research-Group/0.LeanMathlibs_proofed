import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.SncCharts.Definitions
namespace Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.CrossingCentre
open IsLocalRing

universe u

section

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt {C : Type u} [CommRing C] (E : Ideal C) (Q : Ideal C) [Q.IsPrime] : ℕ :=
  _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount (E.map (algebraMap C (Localization.AtPrime Q)))

def _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.crossingCentre {C : Type u} [CommRing C] (E : Ideal C) (s : ℕ) : Ideal C :=
  sInf {Q : Ideal C | ∃ _ : Q.IsPrime, s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt E Q}

end

end Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.CrossingCentre
