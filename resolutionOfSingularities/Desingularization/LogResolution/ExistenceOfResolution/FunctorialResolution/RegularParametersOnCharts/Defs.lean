import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.RingTheory.RegularLocalRing.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.Defs
open AlgebraicGeometry

universe u

section

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient {V : Scheme.{u}} {p : ℕ} [Fact p.Prime] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) : Type u := χ.S ⧸ Ideal.span {χ.C.equation p}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal {V : Scheme.{u}} {p : ℕ} [Fact p.Prime] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (I : V.IdealSheafData) : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) :=
  Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient {V : Scheme.{u}} {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j).map (Ideal.Quotient.mk _)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.RegularQuotientOfCodimAt {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] (J : Ideal A) (c : ℕ) : Prop :=
  IsRegularLocalRing (Localization.AtPrime P) ∧
  IsRegularLocalRing (Localization.AtPrime P ⧸ J.map (algebraMap A (Localization.AtPrime P))) ∧
  (c : WithBot ℕ∞) + ringKrullDim (Localization.AtPrime P ⧸ J.map (algebraMap A (Localization.AtPrime P))) ≤
    ringKrullDim (Localization.AtPrime P)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalRegularity (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
    (∃ Tl : χ.S, χ.IsLiftOfSection E.boundaryFunction Tl ∧ Tl ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j →
    ∀ hP : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j).IsPrime, haveI := hP; _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.RegularQuotientOfCodimAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I) E.c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalQuotientRegularity (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
    (∃ Tl : χ.S, χ.IsLiftOfSection E.boundaryFunction Tl ∧ Tl ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j →
    ∀ hP : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j).IsPrime, haveI := hP;
      IsRegularLocalRing (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j) ⧸
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I).map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j))))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalHeightBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
    (∃ Tl : χ.S, χ.IsLiftOfSection E.boundaryFunction Tl ∧ Tl ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j →
    ∀ hP : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j).IsPrime, haveI := hP;
      (E.c : WithBot ℕ∞) + ringKrullDim (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j) ⧸
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I).map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j)))) ≤
        ringKrullDim (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.Defs
