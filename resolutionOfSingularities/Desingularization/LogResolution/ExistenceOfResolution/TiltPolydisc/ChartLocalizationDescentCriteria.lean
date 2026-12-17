import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLocalizationDescentOfNormality
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EquationQuotientTranscendenceDegree
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLocalizationDescentCriteria
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartLocalizationDescent_of_normalLocalization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (hNL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalLocalizationIsPoint Λ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator V Λ kb :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartLocalizationDescent_of_transcendenceFacts_of_normalLocalization V Λ kb M0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.trdeg_equationQuotient_eq p) hNL

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartLocalizationDescent_of_normalizationFinite (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator V Λ kb := by
  haveI : IsNoetherianRing Λ := IsLocalization.isNoetherianRing M0 Λ inferInstance
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartLocalizationDescent_of_normalLocalization V Λ kb M0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalLocalizationPoint_of_normalizationFinite Λ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ) hNF)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLocalizationDescentCriteria
