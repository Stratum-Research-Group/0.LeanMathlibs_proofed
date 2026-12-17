import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricPointOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialLocalFormOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LocallyToricRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndAdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem radiusTorsorChartExists : RadiusTorsorChartExists Λ p κ red s t φ := fun hW =>
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hW
  radiusTorsorChartExists_of_properties Λ p κ red s t φ (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hW hFN)
    (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hW hFN) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hW hFN) hW

theorem radiusTorsorToricAtPoint_of_existsToricChart (hE : LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hToricBaseChange : LogRegularToricCharts.ToricChartBaseChange Λ) : RadiusTorsorToricAtPoint Λ p κ red s t φ := fun hW =>
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hW
  radiusTorsorPointIsToric_of_radiusTorsorChartExists Λ p κ red s t φ hFN (monomialEqProdChartCoordMulUnit Λ p κ red s t φ (ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime Λ))
    (LocalToricForm.radiusTorsorMonomialLocalForm_of_finiteNormalization Λ p κ red s t φ hFN hE LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartIsLogRegular_via_flatCriteria hToricBaseChange
      (LogRegularToricCharts.toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ FlatnessAndRegularity.flatOfFlatModRegularElement.{u} FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}))
    (radiusTorsorChartExists Λ p κ red s t φ) hW

theorem radiusTorsorLocallyToric_of_existsToricChart (hE : LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hToricBaseChange : LogRegularToricCharts.ToricChartBaseChange Λ) : RadiusTorsorLocallyToric Λ p κ red s t φ :=
  radiusTorsorLocallyToric_of_chartExists_of_toricAtPoint Λ p κ red s t φ (radiusTorsorChartExists Λ p κ red s t φ) (radiusTorsorToricAtPoint_of_existsToricChart Λ p κ red s t φ hE hToricBaseChange)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
