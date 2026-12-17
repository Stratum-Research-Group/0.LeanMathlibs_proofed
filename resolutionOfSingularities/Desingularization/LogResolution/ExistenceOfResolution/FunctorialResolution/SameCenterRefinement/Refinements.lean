import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.Refinements
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.PointRefinement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₁ X.π → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₂ X.π →
  ∀ (j₁ : χ₁.S →+* WittVector p O) (j₂ : χ₂.S →+* WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ →
  ∃ (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ'' X.π ∧
  ∃ (Ψ : χ₁.S →+* χ''.S) (e : Fin χ₁.n ≃ Fin χ''.n) (v : χ''.S)
    (φ₁ : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p}))
    (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₂.C χ''.C) (φ₂ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p}))
    (j : χ''.S →+* WittVector p O),
    (∀ i, Ψ (χ₁.C.coord i) = χ''.C.coord (e i)) ∧ (∀ i, i ∈ χ₁.C.xs ↔ e i ∈ χ''.C.xs) ∧
    IsUnit v ∧ Ψ (χ₁.C.equation p) = v * χ''.C.equation p ∧
    φ₁.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ ∧
    χ''.c = Spec.map (CommRingCat.ofHom φ₁) ≫ χ₁.c ∧
    φ₂.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
    χ''.c = Spec.map (CommRingCat.ofHom φ₂) ≫ χ₂.c ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ'' j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ₁.C j₁ (j.comp Ψ) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ₂.C j₂ (j.comp Φ.Φ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.LogLiftRefinement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ₂ χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₂ X.π → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₀ X.π →
  ∀ (φ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (χ₀.S ⧸ Ideal.span {χ₀.C.equation p})),
    χ₀.c = Spec.map (CommRingCat.ofHom φ) ≫ χ₂.c →
  ∀ w₀ : Spec (CommRingCat.of (χ₀.S ⧸ Ideal.span {χ₀.C.equation p})), χ₀.c.base w₀ ∈ (X.π.support : Set X.V) →
  ∃ (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ'' X.π ∧
  ∃ (Ψ : χ₀.S →+* χ''.S) (e : Fin χ₀.n ≃ Fin χ''.n) (v : χ''.S)
    (φ₀ : (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p})) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₂.C χ''.C),
    (∀ i, Ψ (χ₀.C.coord i) = χ''.C.coord (e i)) ∧ (∀ i, i ∈ χ₀.C.xs ↔ e i ∈ χ''.C.xs) ∧
    IsUnit v ∧ Ψ (χ₀.C.equation p) = v * χ''.C.equation p ∧
    φ₀.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ ∧
    χ''.c = Spec.map (CommRingCat.ofHom φ₀) ≫ χ₀.c ∧
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₀)) ∧ w₀ ∈ Set.range (Spec.map (CommRingCat.ofHom φ₀)).base ∧
    (φ₀.comp φ).comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.Refinements
