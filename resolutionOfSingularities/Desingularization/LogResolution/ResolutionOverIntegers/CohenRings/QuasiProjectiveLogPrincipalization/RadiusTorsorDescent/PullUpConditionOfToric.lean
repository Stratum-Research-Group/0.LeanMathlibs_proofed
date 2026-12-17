import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.PullUpOfRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TraceDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorFrameConditions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mm : ℕ} {s : Fin e → k}
  {tt : Fin mm → k} {φ : k →+* k}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

theorem pullUpCondition_radiusTorsor_of_toric [FaithfulSMul k K] (hB : FrobeniusLiftBase k p κ red s tt φ) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties k tt)
    (hOK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase k p tt B) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.DominatedByMonomialsLiftsToRadiusTorsor κ V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isDomain_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isNoetherianRing_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.charZero_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.fact_normalizationFinite_of_frobeniusLiftBase hB
  intro _ _ r₀ D s0 J hs hJ w hw h
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+2)
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.faithfulSMul_radiusTorsorFrame_field T i D
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.twoIdealPointPredicates_iff] at h ⊢
  have hsc : BoundaryContainsParameters (T.X' (i+2)).F tt :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k) B.F hOK.2.1 (T.X' (i+2))
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.pullUp_of_restriction_radiusTorsor hTor.goodOpen hTor.radiusTorsorOfIdeals_isLogRegular hsc D.rad
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.RadiusTorsorIntegrality.radius_pos_of_isRadiusTorsorVariable D.rad) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.principal_of_mem_over_sncBase (T.X' (i+2)))
    ⟨hs.1, hs.2.1, hs.2.2.1⟩ ⟨hJ.1, hJ.2.1, hJ.2.2.1⟩ hw h

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorFrameConditions
