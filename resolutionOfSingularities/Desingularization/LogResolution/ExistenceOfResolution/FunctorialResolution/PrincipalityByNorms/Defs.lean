import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.NonarchimedeanNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.Defs
open AlgebraicGeometry CategoryTheory Topology
open scoped NNReal

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.StalkPrimeIsGeneralization : Prop :=
  ∀ (X : Scheme.{u}) (x : X) (q : Ideal (X.presheaf.stalk x)), q.IsPrime →
    ∃ (x' : X) (h : x' ⤳ x), ∀ a, IsUnit (X.presheaf.stalkSpecializes h a) ↔ a ∉ q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.NormSupremumComparison : Prop :=
  ∀ (Y V : Scheme.{u}) (f : Y ⟶ V) (I : V.IdealSheafData) (A : Type u) [CommRing A] [IsLocalRing A]
    (ρ : Spec (CommRingCat.of A) ⟶ Y) (y : Y) (h : ρ.base (IsLocalRing.closedPoint A) ⤳ y)
    (U : Y.affineOpens) (hy : y ∈ U.1) (nm : A → ℝ≥0), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm nm →
    IsLUB ((fun x => (nm ((Scheme.stalkClosedPointTo ρ).hom
        (Y.presheaf.stalkSpecializes h (Y.presheaf.germ U.1 y hy x))) : ℝ)) ''
        ((I.comap f).ideal U : Set Γ(Y, U.1)))
      (sSup ((fun a => (nm a : ℝ)) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap (ρ ≫ f))))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IdealNormEqSupremum (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (J : V.IdealSheafData) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = sSup ((fun a => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ.C.equation p)) a : ℝ)) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PowerFactorsIntoBoundary : Prop :=
  ∀ (Y : Scheme.{u}) (B : ℕ → Set Y) (I : Y.IdealSheafData) (y : Y), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt Y B I y → (∀ n, IsClosed (B n)) →
    ∀ (r : ℕ) (b : Fin r → Y.presheaf.stalk y) (ι : {n : ℕ // y ∈ B n} → Fin r), Function.Injective ι →
    (∀ (n : {n : ℕ // y ∈ B n}) (y' : Y) (h' : y' ⤳ y),
      y' ∈ B n.1 ↔ ¬ IsUnit (Y.presheaf.stalkSpecializes h' (b (ι n)))) →
    ∃ (N : ℕ) (e : Fin r → ℕ) (U : Y.affineOpens) (hy : y ∈ U.1) (f : Γ(Y, U.1)), 0 < N ∧
      I.ideal U = Ideal.span {f} ∧
      ∃ c : Y.presheaf.stalk y, IsUnit c ∧ (Y.presheaf.germ U.1 y hy f) ^ N = c * ∏ i, b i ^ e i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltNormNonzeroOffBoundary (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    ∀ (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
    ∀ (_ : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))
      (P' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ W), P' ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j →
    ∀ (w : W) (h : P'.base (IsLocalRing.closedPoint _) ⤳ w) (x : W.presheaf.stalk w),
      (∀ (w'' : W) (h'' : w'' ⤳ w), w'' ∉ ((X.π.comap ν).support : Set W) →
        IsUnit (W.presheaf.stalkSpecializes h'' x)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ.C.equation p)) ((Scheme.stalkClosedPointTo P').hom (W.presheaf.stalkSpecializes h x)) ≠ 0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.Defs
