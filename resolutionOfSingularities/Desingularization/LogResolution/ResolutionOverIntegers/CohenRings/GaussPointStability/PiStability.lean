import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveReflexivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u
variable (k : Type u) [CommRing k]

theorem openMoveRefl_of_sharpSurjective [IsLocalRing k] (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hSh : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
      SharpSurjectiveOfAlgClosed V)
    (hZ : ExistsChartLiftOfUntiltPoint k) : GaussPoint.OpenMoveRefl k :=
  isMove_refl k hM hB (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k)
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB) hSh hZ

theorem piStable_of_monomialConstantOnBalls [IsLocalRing k] (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hMonomialNormConstOnOpenBall : MonomialNormConstOnOpenBall k) :
    GaussPoint.BoundaryIdealStable k :=
  boundaryIdealStable hM hB hPt (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k)
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB) hMonomialNormConstOnOpenBall

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity
