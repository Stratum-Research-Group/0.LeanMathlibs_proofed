import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.LiftAlongPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.Definitions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ClosedPointsLiftAlongSmoothPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V V' W W' : Scheme.{u}) (f : V' ⟶ V) (ν : W ⟶ V) (ν' : W' ⟶ V') (g : W' ⟶ W), IsPullback g ν' ν f → Smooth f →
    LocallyOfFiniteType ν → (∃ sV : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)), LocallyOfFiniteType sV) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (ξ : WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ →
  ∀ (P₀ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ W) (w : W) (w' : W'),
    (∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})))) → P₀.base x = w) →
    g.base w' = w →
    ∃ P₁ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ W', P₁ ≫ g = P₀ ∧
      ∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})))) → P₁.base x = w'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointsLiftWithTiltPoints (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
  ∀ Q : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ X'.V, Q ≫ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j →
  ∃ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X' L' γ' ∧
  ∃ (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C) (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (φb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)})),
    φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
    φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
    χ'.c ≫ f = Spec.map (CommRingCat.ofHom φq) ≫ χ.c ∧
    Smooth (Spec.map (CommRingCat.ofHom φb)) ∧
    (∀ m, (Spec.map (CommRingCat.ofHom φb)).base ⁻¹' (⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ'.C l) ∧
  ∃ (j' : χ'.S →+* WittVector p O) (τb' : (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}) →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ'.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') ∧ τb'.comp φb = τb ∧
    ∃ e : Ideal.span {j (χ.C.equation p)} = Ideal.span {j' (χ'.C.equation p)},
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' = Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e).toRingHom) ≫ Q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.TiltIdealsAreSncInputs (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J Θ.D χ L tb Jb → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput (tb.colour χ.C L) Jb

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointsLift (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
  ∀ Q : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ X'.V, Q ≫ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j →
  ∃ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X' L' γ' ∧
  ∃ (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C) (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (φb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)})),
    φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
    φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
    χ'.c ≫ f = Spec.map (CommRingCat.ofHom φq) ≫ χ.c ∧
    Smooth (Spec.map (CommRingCat.ofHom φb)) ∧
    (∀ m, (Spec.map (CommRingCat.ofHom φb)).base ⁻¹' (⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ'.C l) ∧
  ∃ η' : (χ'.S ⧸ Ideal.span {χ'.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}),
    Spec.map (CommRingCat.ofHom η') ≫ χ'.c = Q ∧
    η'.comp φq = Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.TiltPointsLiftExactly (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X' L' γ' →
  ∀ (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C) (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (φb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)})),
    φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ →
    φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ →
    χ'.c ≫ f = Spec.map (CommRingCat.ofHom φq) ≫ χ.c →
    Smooth (Spec.map (CommRingCat.ofHom φb)) →
    (∀ m, (Spec.map (CommRingCat.ofHom φb)).base ⁻¹' (⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ'.C l) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
  ∀ j' : χ'.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' →
    Ideal.span {j' (χ'.C.equation p)} = Ideal.span {j (χ.C.equation p)} →
    (∀ x, j' (Φ.Φ x) - j x ∈ Ideal.span {j (χ.C.equation p)}) →
    ∃ τb' : (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}) →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ'.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') ∧ τb'.comp φb = τb

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.Definitions
