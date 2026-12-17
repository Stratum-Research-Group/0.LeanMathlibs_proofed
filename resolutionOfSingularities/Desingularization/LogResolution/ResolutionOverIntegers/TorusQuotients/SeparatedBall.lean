import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

theorem isSeparatedSpace_of_isNormalVariety {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W : PointSpace k K} (h : IsNormalVariety W) :
    IsSeparatedSpace W := h.2

theorem isSeparatedSpace_mono {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W U : PointSpace k K} (h : IsSeparatedSpace W)
    (hU : U ⊆ W) : IsSeparatedSpace U :=
  fun R hR R' hR' O hO d d' => h R (hU hR) R' (hU hR') O hO d d'

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
