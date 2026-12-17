import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.Composition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.RefinementConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleRefinementAtPoints (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X₁ X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f₁ : X'.V ⟶ X₁.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X₁ X' f₁ →
  ∀ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X₁.V p) (L₁ : Fin s → Finset (Fin χ₁.n)) (γ₁ : Fin χ₁.n → ℕ), χ₁.IsStrictWithColours X₁ L₁ γ₁ →
  ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X' L' γ' →
  ∀ (w' : χ'.Domain) (w₁ : χ₁.Domain), χ'.c.base w' ∈ (X'.π.support : Set X'.V) → χ₁.c.base w₁ = f₁.base (χ'.c.base w') →
  ∃ (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L'' : Fin s → Finset (Fin χ''.n)) (γ'' : Fin χ''.n → ℕ) (w'' : χ''.Domain)
    (φ : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p})),
    χ''.IsStrictWithColours X' L'' γ'' ∧
    (IsOpenImmersion χ₁.c → IsOpenImmersion χ'.c → IsOpenImmersion χ''.c) ∧
    χ''.c ≫ f₁ = Spec.map (CommRingCat.ofHom φ) ≫ χ₁.c ∧ (Spec.map (CommRingCat.ofHom φ)).base w'' = w₁ ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X' X' (𝟙 X'.V) χ' L' χ'' L'' w'' w'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogRefinementAtPoints (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X₁ X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f₁ : X'.V ⟶ X₁.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X₁ X' f₁ →
  ∀ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X₁.V p) (L₁ : Fin s → Finset (Fin χ₁.n)) (γ₁ : Fin χ₁.n → ℕ), χ₁.IsStrictWithColours X₁ L₁ γ₁ →
  ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X' L' γ' →
  ∀ (φ : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p})),
    χ'.c ≫ f₁ = Spec.map (CommRingCat.ofHom φ) ≫ χ₁.c →
  ∀ w' : χ'.Domain, χ'.c.base w' ∈ (X'.π.support : Set X'.V) →
  ∃ (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L'' : Fin s → Finset (Fin χ''.n)) (γ'' : Fin χ''.n → ℕ) (w'' : χ''.Domain),
    χ''.IsStrictWithColours X' L'' γ'' ∧ (IsOpenImmersion χ'.c → IsOpenImmersion χ''.c) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X₁ X' f₁ χ₁ L₁ χ'' L'' w'' ((Spec.map (CommRingCat.ofHom φ)).base w') ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X' X' (𝟙 X'.V) χ' L' χ'' L'' w'' w'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.RefinementConditions
