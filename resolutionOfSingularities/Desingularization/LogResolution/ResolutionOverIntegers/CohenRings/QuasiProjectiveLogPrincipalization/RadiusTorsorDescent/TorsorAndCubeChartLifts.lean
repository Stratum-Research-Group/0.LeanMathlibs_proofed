import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StablePullbackToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TubePointsCenteredInLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

theorem exists_lift_of_torsor_and_cube_charts (hAx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V tt B T) (hTL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints.RestrictionMapsTorsorPointsToCubePoints T i)
    (hCC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints.CubeTubePointsCentredInLogBlowup V tt T i) (hTC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints.TorsorTubePointsCentredInLogBlowup V tt T i) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints.NormSpherePointCentredInTorsorLogBlowup V tt T i := by
  intro r₀ D V'' Vc2 m hV'' hVc2 hIsLogBlowup hTLB w₂ hw hres
  have ha := hTL r₀ D w₂ hw
  have hb : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf (i+1)) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf (i+2)) w₂) ∈ (T.X' (i+1)).F.normSphere :=
    hAx.res_L (i+1) ⟨_, ha⟩
  exact ⟨ha, hb, hTC r₀ D Vc2 m hVc2 hTLB w₂ hw (hCC V'' Vc2 hV'' hVc2 hIsLogBlowup _ ha hres)⟩

theorem stability_lifts_of_isAdmissibleBase [FaithfulSMul k K] (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tt φb) (hAx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V tt B T)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase k p tt B) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BaseBoundaryVariety.StablePullbackToRadiusTorsor k p κ red sb tt φb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints.PullFromCubeIsStableAdmissible κ V tt T i := by
  intro hG r₀ D J hJ
  exact hS hR K O V B T hAx hG hB (i+2) r₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.toTorsorFrame T i D) J hJ

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints
