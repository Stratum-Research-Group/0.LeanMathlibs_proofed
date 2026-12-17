import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.BlowupModelSeparated
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace BallMembership

variable {k : Type u} [CommRing k]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {K : Type u} [Field K] [Algebra k K] [Algebra k (WittVector p O)]

theorem isSeparatedSpace_of_isOpenSubspace {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} (hW : F.IsBlowupModel W) (hV : IsOpenSubspace V W) :
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V :=
  fun R hR R' hR' O' hO d1 d2 => blowupModelSeparated k K j F W hW R (hV.1 hR) R' (hV.1 hR') O' hO d1 d2

end BallMembership

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
