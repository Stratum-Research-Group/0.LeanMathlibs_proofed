import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.CanonicalBodiesAndHomogeneousIdeals
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangedChartsOverlap {k : Type u} [Field k] {s : ℕ} (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsDomain Γ(W.variety.X, ⊤)] [IsDomain Γ(Y.variety.X, ⊤)]
    (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)) (a : Γ(Y.variety.X, ⊤)) {r : ℕ}
    (R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
    (C C' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) {sz : ℕ}
    (zG zG' : Fin sz → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) (cπ cπ' : FractionRing Γ(W.variety.X, ⊤))
    (nπ nπ' : Fin r → ℤ) : Prop :=
  ∃ (c : FractionRing Γ(Y.variety.X, ⊤)) (m : Fin r → ℤ), c ≠ 0 ∧
    let B := Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
      {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}
    AddMonoidAlgebra.single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R ∧
    Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}) ∧
    (∃ (c' : FractionRing Γ(Y.variety.X, ⊤)) (m' : Fin r → ℤ), c' ≠ 0 ∧ AddMonoidAlgebra.single m' c' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') =
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m'})) ∧
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R')) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) ''
        (Algebra.adjoin k ((φ₁ '' (C : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (C' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ B) :
          Set (FractionRing Γ(Y.variety.X, ⊤))) ∧
    (∀ l : Fin sz,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R'))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) '' zG l) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R'))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) '' zG' l)) ∧
    (∀ D : Fin r,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R'))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) ''
          ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R))) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R'))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) ''
          ((fun x : R' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R' cπ' nπ' : Set R')))) ∧
    (∃ ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R, (∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r).coeff)) ∧ ψ.Flat) ∧
    ∃ ψ' : R' →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R', (∀ x : R', ((ψ' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r).coeff)) ∧ ψ'.Flat

def _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeDivisorIdeal : Prop :=
  ∀ (k : Type u) [Field k] (s : ℕ) (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)]
    [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
    (∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (b.morphism.appTop.hom x)) →
    ∀ (a : Γ(Y.variety.X, ⊤)), a ≠ 0 → ∀ (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)),
    (∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ R) →
    ∀ (D : Fin r) (cπ : FractionRing Γ(W.variety.X, ⊤)) (nπ : Fin r → ℤ),
    let B := Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
      {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
      (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ ''
        ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R)))

end

end Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.CanonicalBodiesAndHomogeneousIdeals
