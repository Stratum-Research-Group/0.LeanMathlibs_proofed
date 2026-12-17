import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltNormConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltPairThroughVariety (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s n : ℕ) (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S), IsDomain (S ⧸ Ideal.span {((p : ℕ) : S)}) →
  ∀ (γ : Fin n → ℕ), (∀ l ∈ C.xs, 1 ≤ γ l) → ∀ (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (L : Fin s → Finset (Fin n)), (∀ m, L m ⊆ C.xs) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ τb τb' : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') →
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') : ℝ) < Vp.v (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (C.coord l) ^ γ l) →
  ∃ (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (a b : R.X ⟶ tb.Vb.X) (ρ : Spec (CommRingCat.of O) ⟶ R.X) (ζ : R.X) (Z : Set R.X),
    Smooth a ∧ Smooth b ∧ a ≫ tb.Vb.s = R.s ∧ b ≫ tb.Vb.s = R.s ∧
    (∀ m, a ⁻¹' tb.colour C L m = b ⁻¹' tb.colour C L m) ∧
    ρ ≫ a = tb.point τb ∧ ρ ≫ b = tb.point τb' ∧
    (∀ x : Spec (CommRingCat.of O), IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρ.base x = ζ) ∧
    IsClosed Z ∧ IsNowhereDense Z ∧
    ∀ (O₁ : Type u) [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁ →
      ∀ σ : Spec (CommRingCat.of O₁) ⟶ R.X,
        (∀ x : Spec (CommRingCat.of O₁), IsClosed ({x} : Set (Spec (CommRingCat.of O₁))) → σ.base x = ζ) →
        (∃ x, σ.base x ∉ Z) →
      ∀ τ₁ τ₂ : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O₁, σ ≫ a = tb.point τ₁ → σ ≫ b = tb.point τ₂ →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₂) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₂) ∧
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V₁ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₂) : ℝ) < V₁.v (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (C.coord l) ^ γ l)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.IdealsEqOfTiltNormsEq (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (I I' : R.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf I' →
  ∀ (ζ : R.X) (Z : Set R.X), IsClosed Z → IsNowhereDense Z →
    (∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ σ : Spec (CommRingCat.of O) ⟶ R.X,
        (∀ x : Spec (CommRingCat.of O), IsClosed ({x} : Set (Spec (CommRingCat.of O))) → σ.base x = ζ) →
        (∃ x, σ.base x ∉ Z) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp σ I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp σ I') →
    ∃ U : R.X.Opens, ζ ∈ U ∧ ∀ W : R.X.affineOpens, W.1 ≤ U → I.ideal W = I'.ideal W

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.IntegrallyClosedSmoothPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (f : R.X ⟶ V.X), Smooth f → ∀ I : V.X.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf (I.comap f)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltNormConditions
