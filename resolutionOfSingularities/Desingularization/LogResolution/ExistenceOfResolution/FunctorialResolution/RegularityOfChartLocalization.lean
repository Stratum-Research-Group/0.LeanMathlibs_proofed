import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.CentrePrimeInQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothLocusRegularStalk
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityOfChartLocalization
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.isRegularLocalRing_localization_chart {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} (hV : ∀ x : V, IsRegularLocalRing (V.presheaf.stalk x))
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  have := χ.et
  let x : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)) := ⟨P, inferInstance⟩
  have hx : x ∈ χ.c.smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_stalk_of_mem_smoothLocus χ.c x hx (hV _)
  exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso _ x).commRingCatIsoToRingEquiv

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.localRegularity_of_localQuotientRegularity_of_localHeightBound {p : ℕ} [Fact p.Prime] (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalQuotientRegularity.{u} p) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalHeightBound.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalRegularity.{u} p := by
  intro E O _ _ _ Vp χ j hCh hT hJ hP
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.isRegularLocalRing_localization_chart E.reg χ _, h1 E O Vp χ j hCh hT hJ hP, h2 E O Vp χ j hCh hT hJ hP⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularParameters_of_localQuotientRegularity_of_localHeightBound {p : ℕ} [Fact p.Prime] (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalQuotientRegularity.{u} p) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalHeightBound.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.ExistsIndependentGenerators.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularParameters_of_localRegularity (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.localRegularity_of_localQuotientRegularity_of_localHeightBound h1 h2)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityOfChartLocalization
