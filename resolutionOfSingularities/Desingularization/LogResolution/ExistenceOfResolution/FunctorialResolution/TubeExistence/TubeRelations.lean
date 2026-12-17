import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section
variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ModelPointOrder : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (x y : S),
    (x ⤳ y ↔ M.point y ≤ M.point x) ∧ (M.point x = M.point y → x = y)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.UnitsAtModelPoints : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (x x' : S)
    (h : x' ⤳ x) (a : S.presheaf.stalk x),
    IsUnit (S.presheaf.stalkSpecializes h a) ↔
      ∃ b ∈ M.point x', M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom a) * b = 1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.SncCoordinatesRegularStalk [IsNoetherianRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)
    (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (x : S) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates (M.point x) (π (M.point x))), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPositiveOrthant C →
    IsRegularLocalRing (S.presheaf.stalk x) ∧
    ∃ (m : ℕ) (z : Fin m → S.presheaf.stalk x), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
      ringKrullDim (S.presheaf.stalk x) = m ∧
      ∃ κ : Fin C.r → Fin m, Function.Injective κ ∧ ∀ i, M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom (z (κ i))) = C.boundaryEquation i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.SncOfPrincipalBoundary [IsNoetherianRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)
    {ι : Type} (B : ι → Set S) (x : S), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt S B x →
    ∀ (U : S.affineOpens) (f : Γ(S, U.1)) (hx : x ∈ U.1), f ∈ nonZeroDivisors Γ(S, U.1) →
    (∀ (x' : S) (h : x' ⤳ x), (¬ IsUnit (S.presheaf.stalkSpecializes h (S.presheaf.germ U.1 x hx f)) ↔
      ∃ n, x ∈ B n ∧ x' ∈ B n)) →
    ∀ π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K, π (M.point x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (M.point x) {M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom (S.presheaf.germ U.1 x hx f))} →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal π (M.point x)

end

section
variable {p : ℕ} [Fact p.Prime] {s : ℕ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) {W : Scheme.{u}}
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowIdeal T Θ X J K ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K ∧ χ.IsStrictWithColours X L γ ∧
    IsOpenImmersion χ.c ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsAdmissibleChart T Θ X J χ L tb Jb

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : Fin s → Finset (Fin χ.n))
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) : Scheme.{u} :=
  (T tb.Vb (tb.colour χ.C L) Jb).Y Θ.m

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : Fin s → Finset (Fin χ.n))
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb ⟶ tb.Vb.X :=
  (T tb.Vb (tb.colour χ.C L) Jb).p Θ.m

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : Fin s → Finset (Fin χ.n))
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (m : ℕ) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) :=
  (T tb.Vb (tb.colour χ.C L) Jb).B Θ.m m

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : Fin s → Finset (Fin χ.n))
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) {W : Scheme.{u}} (ν : W ⟶ V) (w : W)
    (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) : Prop :=
  ∃ (O : Type u) (_ : CommRing O) (_ : CharP O p) (_ : PerfectRing O p) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (_ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
      (_ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) w ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb) (tb.point τb) y

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeColor (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : Fin s → Finset (Fin χ.n))
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) {W : Scheme.{u}} (ν : W ⟶ V) (m : ℕ) : Set W :=
  {w | ∃ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν w y ∧ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb m}

end

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecialization : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ (w₁ w₂ : W) (y₁ y₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν w₁ y₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν w₂ y₂ →
      (w₁ ⤳ w₂ ↔ y₁ ⤳ y₂)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBase : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ w ∈ ((X.π.comap ν).support : Set W), ν.base w ∈ Set.range χ.c.base →
      ∃ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν w y

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverTower : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb).base y ∈ ⋃ m, tb.colour χ.C L m →
      ∃ w : W, ν.base w ∈ Set.range χ.c.base ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν w y

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferSnc : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ w ∈ ((X.π.comap ν).support : Set W), ν.base w ∈ Set.range χ.c.base →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt W (fun m : Fin Θ.s' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeColor T Θ χ L tb Jb ν (m : ℕ)) w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TowerStagesNoetherianClosed : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T →
    ∀ (Vb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (B : Fin s → Set Vb.X) (Jb : Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B Jb → ∀ i : ℕ,
      TopologicalSpace.NoetherianSpace ((T Vb B Jb).Y i) ∧ ∀ m, IsClosed ((T Vb B Jb).B i m)

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TopologicalTubeLemma : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.NoetherianSpace Y] [QuasiSober Y]
    (U Z : Set X) (Rel : X → Y → Prop) (D B : Set Y), IsClosed Z → IsClosed B → B ⊆ D →
    (∀ x₁ x₂ y₁ y₂, Rel x₁ y₁ → Rel x₂ y₂ → (x₁ ⤳ x₂ ↔ y₁ ⤳ y₂)) →
    (∀ x ∈ U ∩ Z, ∃ y, Rel x y) → (∀ y ∈ D, ∃ x ∈ U, Rel x y) → (∀ x y, Rel x y → x ∈ Z) →
    ∃ F : Set X, IsClosed F ∧ U ∩ F = U ∩ {x | ∃ y, Rel x y ∧ y ∈ B}

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.BoundaryPrincipalOnTubes : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ w ∈ ((X.π.comap ν).support : Set W), ν.base w ∈ Set.range χ.c.base →
      ∃ (d : ℕ) (U : W.affineOpens) (g : Γ(W, U.1)), 0 < d ∧ w ∈ U.1 ∧ g ∈ nonZeroDivisors Γ(W, U.1) ∧
        ∀ (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (φ : Γ(W, U.1) →+* R),
          ((J.comap ν).ideal U ^ d).map φ = (Ideal.span {g}).map φ

end

section
variable {p : ℕ} [Fact p.Prime] {s : ℕ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s)
    (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) {W : Scheme.{u}} (ν : W ⟶ V) (w : W) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) : Prop :=
  ∃ (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb) (tb.point τb) y

end

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecializationPointwise : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    ∀ (w₁ w₂ : W) (y₁ y₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν w₁ y₁ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν w₂ y₂ → (w₁ ⤳ w₂ ↔ y₁ ⤳ y₂)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.PerfectValuationAmalgamation : Prop :=
  ∀ (O₁ : Type u) [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁)
    (O₂ : Type u) [CommRing O₂] [CharP O₂ p] [PerfectRing O₂ p] (V₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₂),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₂ →
    ∃ (O₃ : Type u) (_ : CommRing O₃) (_ : CharP O₃ p) (_ : PerfectRing O₃ p) (V₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₃),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₃ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₃ ∧ ∃ (f₁ : O₁ →+* O₃) (f₂ : O₂ →+* O₃),
        (∀ a, V₃.v (f₁ a) = V₁.v a) ∧ (∀ a, V₃.v (f₂ a) = V₂.v a)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelationExtends : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ (O₁ : Type u) [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁)
      (O₃ : Type u) [CommRing O₃] [CharP O₃ p] [PerfectRing O₃ p] (V₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₃) (f : O₁ →+* O₃),
      (∀ a, V₃.v (f a) = V₁.v a) →
      ∀ (w : W) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt V₁ T Θ χ L tb Jb ν w y → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt V₃ T Θ χ L tb Jb ν w y

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsChartModel : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∃ (Kf : Type u) (_ : Field Kf) (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (_ : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
      (Kbf : Type u) (_ : Field Kbf) (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) Kbf) (_ : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) Kbf) (jj : ℕ)
      (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) Kbf jj) (red : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)
      (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) Kbf) (Tf : Finset Kf) (Tbf : Finset Kbf)
      (ptW : W → Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (ptY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb → Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) Kbf),
      Function.Bijective D.ι ∧ Function.Bijective D.ιb ∧ D.algΛ.FiniteType ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R ⊆ F.X ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb ⊆ Fb.X ∧ Function.Surjective red ∧
      (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : Kf)}) ∧
      (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πRb : D.Rb) : Kbf)}) ∧
      (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R) ∧ (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π) R) ∧
      (∀ w, ν.base w ∈ Set.range χ.c.base → ptW w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Tf : Set Kf))) ∧
      (∀ y, ptY y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Tbf : Set Kbf))) ∧
      (∀ w₁ w₂, ν.base w₁ ∈ Set.range χ.c.base → ν.base w₂ ∈ Set.range χ.c.base → (w₁ ⤳ w₂ ↔ ptW w₂ ≤ ptW w₁)) ∧
      (∀ y₁ y₂, (y₁ ⤳ y₂ ↔ ptY y₂ ≤ ptY y₁)) ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
        ∃ (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)) (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) O),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible Vp red D ∧ D.IsMatchedWithPolyCondition Vp Tf Tbf ∧
          ∀ (w : W) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν w y →
            ∃ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) Kbf), D.Corresponds Vp P τ ∧
              _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Tf : Set Kf))) P (ptW w) ∧
              _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Tbf : Set Kbf))) τ (ptY y)

end

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularCoordinates : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    ∀ (w : W) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν w y →
    ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w) (r : ℕ)
      (κ : Fin r → Fin m) (b : Fin r → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalk y),
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧ ringKrullDim (W.presheaf.stalk w) = m ∧
      Function.Injective κ ∧
      (∀ (i : Fin r) (w' : W) (h : w' ⤳ w), ¬ IsUnit (W.presheaf.stalkSpecializes h (z (κ i))) →
        w' ∈ ((X.π.comap ν).support : Set W)) ∧
      (∃ ι : {n : ℕ // y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n} → Fin r, Function.Injective ι ∧
        ∀ (n : {n : ℕ // y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n}) (y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (h' : y' ⤳ y),
          y' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n.1 ↔ ¬ IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalkSpecializes h' (b (ι n)))) ∧
      ∀ (i : Fin r) (w' : W) (h : w' ⤳ w) (y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (h' : y' ⤳ y),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν w' y' →
        (IsUnit (W.presheaf.stalkSpecializes h (z (κ i))) ↔
          IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalkSpecializes h' (b i)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBaseAt : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    ∀ w ∈ ((X.π.comap ν).support : Set W), ν.base w ∈ Set.range χ.c.base → ∃ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν w y

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.BoundaryPrincipalOnCharts : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ w ∈ ((X.π.comap ν).support : Set W), ν.base w ∈ Set.range χ.c.base →
      ∃ (d : ℕ) (U : W.affineOpens) (g : Γ(W, U.1)), 0 < d ∧ w ∈ U.1 ∧ g ∈ nonZeroDivisors Γ(W, U.1) ∧
        (J.comap ν).ideal U ^ d = Ideal.span {g}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularParameters : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    ∀ (w : W) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν w y →
    ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w) (r : ℕ)
      (κ : Fin r → Fin m) (b : Fin r → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalk y),
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧ ringKrullDim (W.presheaf.stalk w) = m ∧
      Function.Injective κ ∧
      (∀ (i : Fin r) (w' : W) (h : w' ⤳ w), ¬ IsUnit (W.presheaf.stalkSpecializes h (z (κ i))) →
        w' ∈ ((X.π.comap ν).support : Set W)) ∧
      (∃ ι : {n : ℕ // y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n} → Fin r, Function.Injective ι ∧
        ∀ (n : {n : ℕ // y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n}) (y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (h' : y' ⤳ y),
          y' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n.1 ↔ ¬ IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalkSpecializes h' (b (ι n)))) ∧
      ∀ (i : Fin r) (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
        ∀ (_ : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) (_ : IsLocalRing O)
          (P' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ W)
          (ρ' : Spec (CommRingCat.of O) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb),
          P' ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j → ρ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb = tb.point τb →
          ∀ (h : P'.base (IsLocalRing.closedPoint _) ⤳ w) (h' : ρ'.base (IsLocalRing.closedPoint O) ⤳ y),
            _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ.C.equation p)) ((Scheme.stalkClosedPointTo P').hom (W.presheaf.stalkSpecializes h (z (κ i)))) =
              Vp.v ((Scheme.stalkClosedPointTo ρ').hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalkSpecializes h' (b i)))

end

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartDimensionBound : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ),
    χ.IsStrictWithColours X L γ → IsOpenImmersion χ.c → (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) → χ.n ≤ X.n

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
