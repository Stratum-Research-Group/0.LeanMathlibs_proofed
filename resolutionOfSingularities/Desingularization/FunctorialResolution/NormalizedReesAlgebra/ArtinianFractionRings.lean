import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.BireesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.CoefficientSubmodules
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.ArtinianFractionRings
universe u

section

open Polynomial

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.isArtinianRing_fractionRing_mvPolynomial (A : Type u) [CommRing A] [IsNoetherianRing A] [IsReduced A] (r : ℕ) :
    IsArtinianRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isArtinianRing_totalRingOfFractions (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.ArtinianFractionRings
