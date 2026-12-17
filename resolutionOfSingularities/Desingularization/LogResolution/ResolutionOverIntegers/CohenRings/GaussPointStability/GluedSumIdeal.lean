import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdealAgreement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GluedSumIdealBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GluedSumIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal Set
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem gluedSumIdealAgreesWithModels_of_boundaryContainsParameters {m : ℕ} {t : Fin m → Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hN2 : NormalizedBlowupCalculus Λ) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ t)
    (hLogRegBlowupPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint Λ t) {F : EquivariantBoundaryVariety Λ K 0} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t)
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) : IdealGluing.GluedSumIdealAgreesWithModels F := by
  intro B1 B2 α β hα hβ
  obtain ⟨M1, hM1⟩ := hM.piPow K 0 F B1.1 B1.2
  obtain ⟨M2, hM2⟩ := hM.piPow K 0 F B2.1 B2.2
  have hr := isAdmissibleIdeal_gluedSumIdeal hM B1 B2 hα hβ (max M1 M2)
  refine ⟨max M1 M2, hr, ?_, ?_, ?_⟩
  · intro w R hR hc hJ hlt
    exact isMutuallyBoundedAt_gluedSumIdeal_of_idealNorm_lt hB hV hI hN hN2 hP hM B1 B2 hα hβ (hM1 _ (le_max_left _ _)) hr w hR hc hJ hlt
  · intro w R hR hc hJ hlt
    have hr' := isAdmissibleIdeal_gluedSumIdeal hM B2 B1 hβ hα (max M1 M2)
    exact isMutuallyBoundedAt_congr (gluedSumIdeal_swap _ _ _ _ _) hr' hr B2 w
      (isMutuallyBoundedAt_gluedSumIdeal_of_idealNorm_lt hB hV hI hN hN2 hP hM B2 B1 hβ hα (hM2 _ (le_max_right _ _)) hr' w hR hc
        (by rw [gluingIdeal_comm]; exact hJ) hlt)
  · intro w R hR1 hR2 hc hJ
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GluedSumIdeal.isMutuallyBoundedAt_gluedSumIdeal_of_mem_logRegularLocus hB hV hI hN hN2 hP hM hGO hLogRegBlowupPoint hsc hπ B1 B2 hα hβ hr w hR1 hR2 hc hJ

end

theorem gluedSumIdealAgreesOfPrincipalBoundary_of_isLogRegular {Λ : Type u} [CommRing Λ] {m : ℕ} {t : Fin m → Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ)
    (hN : NormalizedBlowupProperties Λ) (hN2 : NormalizedBlowupCalculus Λ) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ t)
    (hLogRegBlowupPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.GluedSumIdealAgreesOfPrincipalBoundary Λ t := by
  intro K _ _ _ F hsc hπ
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GluedSumIdeal.gluedSumIdealAgreesWithModels_of_boundaryContainsParameters hB hV hI hN hN2 hP hM hGO hLogRegBlowupPoint hsc hπ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GluedSumIdeal
