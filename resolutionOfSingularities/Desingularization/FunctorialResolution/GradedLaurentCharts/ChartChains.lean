import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
open AlgebraicGeometry CategoryTheory

universe u

section

variable {k : Type u} [Field k]

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : Ideal Γ(W.variety.X, ⊤) :=
  Ideal.span {f | R.unresolvedLocus W ⊆ W.variety.X.zeroLocus (U := ⊤) {f}}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X) : PrimeSpectrum Γ(W.variety.X, ⊤) :=
  (isAffineOpen_top W.variety.X).primeIdealOf ⟨w, trivial⟩

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (𝔞 : Ideal Γ(W.variety.X, ⊤)) : Prop :=
  ∃ (N : Scheme.{u}) (ν : N ⟶ (R.tower W).Y j), IsFinite ν ∧ _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme N ∧
    (∃ U : ((R.tower W).Y j).Opens, Dense (U : Set ((R.tower W).Y j)) ∧ IsIso (ν ∣_ U) ∧
      Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N)) ∧
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain (A : Type u) [CommRing A] (gens : ℕ → ℕ → List (FractionRing A))
    (par : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ → Subalgebra A (FractionRing A)
  | 0, _ => ⊥
  | t + 1, i =>
      _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (normalizedBlowupChain A gens par t (par t i).1 : Set (FractionRing A)) {g | g ∈ gens t (par t i).1}
        ((gens t (par t i).1).getD (par t i).2 1)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainPresentationAt {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)]
    (w : W.variety.X)
    (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (ColIdeal : ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), ℕ → Ideal C) : Prop :=
  ∃ (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
      (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ)),
      let A := Γ(W.variety.X, ⊤)
      let K := FractionRing A
      let ι : A →ₐ[A] K := Algebra.ofId _ _
      let C := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par
      let Sj : Ideal A := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W
      let 𝔟 : Ideal A := Ideal.span {a | ι a ∈ gens 0 0}
      let IW : Ideal A := W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩
      let colId : ∀ i : ℕ, ℕ ⊕ ℕ → Ideal (C n i) := fun i c => Ideal.span {x | (x : K) ∈ col i c}
      R.IsGenericUnresolvedPoint W w ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 ∧ 0 < n ∧ mc 0 = 1 ∧
      (∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine Y.variety.X → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W,
        𝔞.map b₁.morphism.appTop.hom = 𝔞.map b₂.morphism.appTop.hom ∧ 𝔟.map b₁.morphism.appTop.hom = 𝔟.map b₂.morphism.appTop.hom) ∧
      (∀ t < n, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length) ∧
      (∀ t < n, ∀ i < mc t, ∀ l < (gens t i).length, ∃ i' < mc (t + 1), par t i' = (i, l)) ∧
      (∀ t < n, ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ C t i ∧ g ∈ nonZeroDivisors K) ∧
      (∀ g ∈ gens 0 0, ∃ a : A, ι a = g) ∧
      𝔟 ≤ Sj ∧
      (∃ N : ℕ, 𝔟 ≤ 𝔞 ^ N ∧ ∀ (P : Ideal A) [P.IsPrime], ¬ Sj ≤ P →
        _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔟.map (algebraMap _ (Localization.AtPrime P))) =
          _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet ((𝔞 ^ N).map (algebraMap _ (Localization.AtPrime P)))) ∧
      (∀ i < mc 1, ∃ t ∈ C 1 i, t ∈ nonZeroDivisors K ∧
        Submodule.span (C 1 i) (ι '' (𝔞 : Set A)) = Submodule.span (C 1 i) {t}) ∧
      (∃ e : ℕ, ∀ t < n, 0 < t → ∀ i < mc t, ∀ a ∈ Sj ^ e, ι a ∈ Submodule.span (C t i) {g | g ∈ gens t i}) ∧
      (∀ t < n, ∀ i < mc t, ∀ i' < mc t,
        Submodule.span (Algebra.adjoin A ((C t i : Set K) ∪ C t i')) {g | g ∈ gens t i} =
          Submodule.span (Algebra.adjoin A ((C t i : Set K) ∪ C t i')) {g | g ∈ gens t i'}) ∧
      (∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
        ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w →
        b₂.morphism y = w → ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.variety.X, ⊤)),
          (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
          (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
          ∀ t < n, ∀ i < mc t, ∀ i' < mc t, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
            ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C t i : Set K)) ∪ φ₂ '' (C t i' : Set K)))
              (φ₁ '' {g | g ∈ gens t i})).restrictScalars Γ(Y.variety.X, ⊤))
            ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C t i : Set K)) ∪ φ₂ '' (C t i' : Set K)))
              (φ₂ '' {g | g ∈ gens t i'})).restrictScalars Γ(Y.variety.X, ⊤))) ∧
      (∀ i < mc n, ∀ c ∈ NC, ∀ g ∈ col i c, g ∈ C n i) ∧
      (∀ i < mc n, ∀ (Q : Ideal (C n i)) [Q.IsPrime],
        Q.comap (algebraMap A (C n i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W _hW w).asIdeal →
        IsRegularLocalRing (Localization.AtPrime Q) ∧
        (∃ (d : ℕ) (y : Fin d → C n i), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q y ∧
          ∃ σ : {c : NC // colId i c.1 ≤ Q} → Fin d, Function.Injective σ ∧
            ∀ c, (colId i c.1.1).map (algebraMap (C n i) (Localization.AtPrime Q)) =
              Ideal.span {algebraMap (C n i) (Localization.AtPrime Q) (y (σ c))}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          IW.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          Sj.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (IW.map (algebraMap A (C n i)) ≤ Q → ∃ c ∈ NC, colId i c ≤ Q)) ∧
      (∀ i < mc n, ∀ m : ℕ, Sum.inl m ∈ NC →
        (∀ (Q : Ideal (C n i)) [Q.IsPrime], ¬ Sj.map (algebraMap A (C n i)) ≤ Q →
          (colId i (Sum.inl m) ≤ Q ↔ ColIdeal (C n i) m ≤ Q)) ∧
        ∀ Q ∈ (colId i (Sum.inl m)).minimalPrimes, ¬ Sj.map (algebraMap A (C n i)) ≤ Q) ∧
      (∀ i < mc n, ∀ m : ℕ, Sum.inl m ∉ NC → ∀ (Q : Ideal (C n i)) [Q.IsPrime],
        Q.comap (algebraMap A (C n i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W _hW w).asIdeal → ¬ ColIdeal (C n i) m ≤ Q) ∧
      (∀ i < mc n, ∀ (Q : Ideal (C n i)) [Q.IsPrime], Q.comap (algebraMap A (C n i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W _hW w).asIdeal →
        (Sj.map (algebraMap A (C n i)) ≤ Q ↔ ∃ m, Sum.inr m ∈ NC ∧ colId i (Sum.inr m) ≤ Q)) ∧
      (∀ i < mc n, ∀ i' < mc n, ∀ c ∈ NC,
        Submodule.span (Algebra.adjoin A ((C n i : Set K) ∪ C n i')) {g | g ∈ col i c} =
          Submodule.span (Algebra.adjoin A ((C n i : Set K) ∪ C n i')) {g | g ∈ col i' c}) ∧
      (∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
        ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w →
        b₂.morphism y = w → ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.variety.X, ⊤)),
          (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
          (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
          ∀ i < mc n, ∀ i' < mc n, ∀ c ∈ NC, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
            ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C n i : Set K)) ∪ φ₂ '' (C n i' : Set K)))
              (φ₁ '' {g | g ∈ col i c})).restrictScalars Γ(Y.variety.X, ⊤))
            ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C n i : Set K)) ∪ φ₂ '' (C n i' : Set K)))
              (φ₂ '' {g | g ∈ col i' c})).restrictScalars Γ(Y.variety.X, ⊤)))

abbrev _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily : Type (u + 1) :=
  ∀ (k : Type u) [Field k] (s j : ℕ) (_ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))), ℕ → Ideal C

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsChainPresentationEverywhere (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X), R.IsGenericUnresolvedPoint V ξ →
    ∃ (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (_ : IsDomain Γ(W.variety.X, ⊤)) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (_ : a.morphism w = ξ)
      (𝔞 : Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainPresentationAt R W hW w 𝔞 (CI k s j R W)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
