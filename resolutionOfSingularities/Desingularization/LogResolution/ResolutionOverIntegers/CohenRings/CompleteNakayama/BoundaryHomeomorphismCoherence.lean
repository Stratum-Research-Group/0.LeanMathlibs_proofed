import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.BoundaryHomeomorphism
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FiniteNormalizationCase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ReesConditionComparison
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem boundaryHomeomorphismCoherent_of_centerLeIffTiltCenterLe (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hTC : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB) : BoundaryHomeomorphismCoherent V Λ κ hB :=
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase hB
  boundaryHomeomorphismCoherent_of_valuativeCriterion V Λ κ hB hTC (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase Λ p κ red₀ s t φ hB)
    (fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.everyPointCorrespondsToTilt V n S) (fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.correspondenceIffNearTeichmullerLift V n S)
    (fun K Kb _ _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.existsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.idealSheafProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties κ)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.normalizedBlowupProperties κ hF) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativeCriterion κ)

theorem boundaryHomeomorphismCoherent_of_reesConditionIff (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hReesIffTiltRees : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.ReesConditionIffTiltReesCondition V Λ κ hB) : BoundaryHomeomorphismCoherent V Λ κ hB :=
  boundaryHomeomorphismCoherent_of_centerLeIffTiltCenterLe V Λ κ hB hFN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.centerLeIffTiltCenterLe_of_finiteNormalization V Λ κ hB hFN hReesIffTiltRees)

theorem boundaryHomeomorphismCoherent_of_reesPrimesConstant (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hReesPrimesConstantOnPolydisc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ReesPrimesConstantOnPolydisc V Λ κ hB) (hVT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltIntegralClosureOfNormBound V Λ κ hB)
    (hVU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltIntegralClosureOfNormBound V Λ κ hB) (hTiltReesPrimesEq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesPrimesEqOfMaxNormConstOnPolydisc V Λ κ hB) : BoundaryHomeomorphismCoherent V Λ κ hB := by
  intro hAC hF1
  exact boundaryHomeomorphismCoherent_of_reesConditionIff V Λ κ hB hFN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.reesConditionIffTiltReesCondition_of_normBounds V Λ κ hB hF1 hReesPrimesConstantOnPolydisc hVT hVU hTiltReesPrimesEq) hAC hF1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
