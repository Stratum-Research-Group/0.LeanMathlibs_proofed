import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.RankSuccResolutionOfNullCubeTube
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCubeLocalization
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem resolutionOfRankSuccResolution_of_jacobianIdealStrictlyStable (hNF : NullFamilyOfCover k) (hJJ : PowUniformizerLeJacobianIdeal k) (hSt : JacobianIdealStrictlyStable k) (hInv : NullCubeLocalization.FittingIdealTorusInvariant k)
    (hLoc : NullCubeLocalization.FittingIdealIndependentOfPresentation k) (hMono : JacobianIdealMonomialAtGood k) (hGD : NullCubeLocalization.GoodDescendsAlongCube k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution k :=
  resolutionOfRankSuccResolution_of_existsNullCubeLocalizationWithTube k
    (NullCubeLocalization.existsNullCubeLocalizationWithTube (generalProperties k) (familyProperties k) (orderCalculus k) (existsCubeOneVariable k) hSt hInv hLoc hMono hGD) hNF hJJ

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
