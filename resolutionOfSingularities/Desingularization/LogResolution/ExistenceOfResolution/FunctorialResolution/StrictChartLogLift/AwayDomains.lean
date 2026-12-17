import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.QuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.AwayDomains
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.isNoetherianRing_chart {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) : IsNoetherianRing χ.S := by
  letI := χ.C.τ.toAlgebra
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin χ.n) ℤ) χ.S := χ.C.eft
  exact Algebra.EssFiniteType.isNoetherianRing (MvPolynomial (Fin χ.n) ℤ) χ.S

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.exists_away_domain_of_mem {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (w : χ.Domain) :
    ∃ h : χ.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ h ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal ∧
      IsDomain (Localization.Away h ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p}) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.isNoetherianRing_chart χ
  let F : χ.S := χ.C.equation p
  let w' : PrimeSpectrum (χ.S ⧸ Ideal.span {F}) := w
  have hregE : IsRegularLocalRing (Localization.AtPrime w'.asIdeal) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.isRegularLocalRing_atPrime_of_stalk
    have := χ.et
    have : IsLocallyNoetherian χ.Domain :=
      (inferInstance : IsLocallyNoetherian (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {F}))))
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale χ.c w (X.crs.2.2.2.2.1 _)
  obtain ⟨h, hQ, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_isDomain_away_quotient F w'.asIdeal inferInstance
  refine ⟨h, hQ, ?_⟩
  have hd := H h dvd_rfl hQ
  have hFF : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p = algebraMap χ.S (Localization.Away h) F :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ _
  rw [hFF]
  exact hd

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.AwayDomains
