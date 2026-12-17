import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallChartOfToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricChartOfBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToroidalChartOfZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricBaseChangeChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricChartCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionAndPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem radiusTorsorBallChart_of_toricLocalAndToricChart (hA : RadiusTorsorLocallyToric Λ p κ red s t φ) (hB : ToricBaseChangeChartExists Λ p κ red s t φ) :
    LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ :=
  radiusTorsorBallChart_of_toroidalChart Λ p κ red s t φ (radiusTorsorToricChart_of_locallyToric_of_baseChange Λ p κ red s t φ hA hB)

theorem radiusTorsorBallChart_of_toricChartExists_of_zariskiChart (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hTZ : ZariskiChartOfFreeToroidalChart Λ p κ red s t φ)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u}) (hER : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hRP : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FormallyEtaleOfRelativelyPerfect.{u, u} p)
    (hCR : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicCompletionIsRelativelyPerfect.{u} p)
    (hFL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ :=
  radiusTorsorBallChart_of_toricLocalAndToricChart Λ p κ red s t φ
    (radiusTorsorLocallyToric_of_existsToricChart Λ p κ red s t φ hE (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartBaseChange Λ hL hER hRP hCR hFL))
    (ToricBaseChange.toricBaseChangeChartExists_of_zariskiChartOfFreeToroidalChart Λ p κ red s t φ hTZ hL hER hRP hCR hFL)

theorem radiusTorsorBallChart_of_toricChartExists (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u}) (hER : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hRP : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FormallyEtaleOfRelativelyPerfect.{u, u} p)
    (hCR : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicCompletionIsRelativelyPerfect.{u} p)
    (hFL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ :=
  radiusTorsorBallChart_of_toricChartExists_of_zariskiChart Λ p κ red s t φ hE (chartCompatibility Λ p κ red s t φ) hL hER hRP hCR hFL

theorem radiusTorsorBallChart : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ :=
  radiusTorsorBallChart_of_toricChartExists Λ p κ red s t φ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.existsToricChartOfPrincipal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u}
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u}

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
