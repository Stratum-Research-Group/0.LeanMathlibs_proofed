import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) : Ideal χ.S :=
  Ideal.comap j (Ideal.span {j (χ.C.equation p)})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependentModSquare {S : Type u} [CommRing S] (P : Ideal S) (Eq : S) {m : ℕ} (g : Fin m → S) : Prop :=
  ∀ (lam : Fin m → S) (t : S), t ∉ P → t * ∑ a, lam a * g a ∈ P ^ 2 ⊔ Ideal.span {Eq} → ∀ a, lam a ∈ P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.JetMatrixIndependent (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
    ∀ (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg →
    ∀ (m : ℕ) (g : Fin m → χ.S) (ss : Fin m → WittVector p O), (∀ a, j (g a) = ss a * j (χ.C.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependentModSquare (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j) (χ.C.equation p) g →
      ∀ μ : Fin m → WittVector p O,
        (∀ i, ∑ a, μ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss a i ∈ Ideal.span {j (χ.C.equation p)}) →
        ∀ a, μ a ∈ Ideal.span {j (χ.C.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.ExistsIndependentGenerators (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp → ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ j E.boundaryFunction → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j E.I →
    ∃ g : Fin E.c → χ.S, (∀ a, Ideal.Quotient.mk _ (g a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E.I.comap χ.c)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependentModSquare (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j) (χ.C.equation p) g

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
