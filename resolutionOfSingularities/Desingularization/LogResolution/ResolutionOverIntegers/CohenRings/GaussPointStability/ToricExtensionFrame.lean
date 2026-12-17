import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

theorem cubeIsFrameOverBase_of_toricExtensionIsVariety (k : Type u) [CommRing k] {mt : ℕ} (t : Fin mt → k) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsCubeFrame k t)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hX : ToricExtensionIsVariety k) (hBl : CubeOpenInMonomialBlowup k) : CubeIsFrameOverBase k t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeFrameOverBase.cubeIsFrameOverBase_of_toricExtensionDominatesUnique k t hB hC (toricExtensionDominatesUnique k hB hV) hI hN
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.pullToExtensionTrans_of_varietyProperties k hV)
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k)
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPow k)
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB)
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.cubeComapBaseMemOfBoundaryUnit_of_toricExtensionIsVariety k hB hV hX) hBl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
