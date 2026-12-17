import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
open AlgebraicGeometry CategoryTheory

universe u

section

variable {k : Type u} [Field k]

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseFieldToFunctionField {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : k →+* FractionRing Γ(W.variety.X, ⊤) :=
  (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))).comp
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.variety.s.appTop).hom

noncomputable abbrev _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : Algebra k (FractionRing Γ(W.variety.X, ⊤)) := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseFieldToFunctionField W).toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}
    (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) :=
  Algebra.adjoin k ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
    (fun b => AddMonoidAlgebra.single 0 b) '' B)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartSkeletonAt {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X)
    (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (CI : ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), ℕ → Ideal C)
    (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (r : ℕ) (cidx : Fin r ↪ ℕ) (Rg : ℕ → Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
    (sz : ℕ) (zG : ℕ → Fin sz → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
    (cπ : ℕ → FractionRing Γ(W.variety.X, ⊤)) (nπ : ℕ → Fin r → ℤ) (τ : ℕ → Fin r → FractionRing Γ(W.variety.X, ⊤)) : Prop :=
      let A := Γ(W.variety.X, ⊤)
      let K := FractionRing A
      let ι : A →ₐ[A] K := Algebra.ofId _ _
      let C := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par
      let Sj : Ideal A := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W
      let 𝔟 : Ideal A := Ideal.span {a | ι a ∈ gens 0 0}
      let IW : Ideal A := W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩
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
      (∀ i < mc n, ∃ h : cπ i ^ 2 * ∏ D : Fin r, τ i D ^ (-(nπ i D)) ∈ C n i,
        ∀ (Q : Ideal (C n i)) [Q.IsPrime], (Sj.map (algebraMap A (C n i)) ≤ Q ↔ (⟨_, h⟩ : C n i) ∈ Q)) ∧
      (∀ i < mc n, ∀ D : Fin r, ∀ (Q : Ideal (C n i)) [Q.IsPrime], ¬ Sj.map (algebraMap A (C n i)) ≤ Q →
        (CI (C n i) (cidx D) ≤ Q ↔ ∀ x : C n i, (∃ h : AddMonoidAlgebra.single 0 (x : K) ∈ Rg i,
          (⟨_, h⟩ : Rg i) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (Rg i) (cπ i) (nπ i)) → x ∈ Q)) ∧
      (∀ i < mc n, ∀ m : ℕ, m ∉ Set.range cidx → ∀ (Q : Ideal (C n i)) [Q.IsPrime],
        Q.comap (algebraMap A (C n i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W _hW w).asIdeal → ¬ CI (C n i) m ≤ Q) ∧
      (∀ i < mc n, ∀ (Q : Ideal (C n i)) [Q.IsPrime], Q.comap (algebraMap A (C n i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W _hW w).asIdeal →
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          IW.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          Sj.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (IW.map (algebraMap A (C n i)) ≤ Q → Sj.map (algebraMap A (C n i)) ≤ Q ∨ ∃ D, CI (C n i) (cidx D) ≤ Q)) ∧
      (∀ i < mc n, ∀ i' < mc n, (∃ (c : K) (m : Fin r → ℤ), c ≠ 0 ∧ AddMonoidAlgebra.single m c ∈ Rg i ∧
        Algebra.adjoin k ((Rg i : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Rg i') = Algebra.adjoin k ((Rg i : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((Rg i : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Rg i')) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) =
          (fun x => AddMonoidAlgebra.single 0 x) '' (Algebra.adjoin A ((C n i : Set K) ∪ C n i') : Set K) ∧
        (∀ l : Fin sz, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((Rg i : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Rg i')) (zG i l) =
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((Rg i : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Rg i')) (zG i' l)) ∧
        (∀ D : Fin r, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((Rg i : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Rg i'))
            ((fun x : Rg i => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (Rg i) (cπ i) (nπ i) : Set (Rg i))) =
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((Rg i : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Rg i'))
            ((fun x : Rg i' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (Rg i') (cπ i') (nπ i') : Set (Rg i'))))) ∧
      (∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
        ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
        ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.variety.X, ⊤)),
          (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
          (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
          ∀ i < mc n, ∀ i' < mc n, ∃ a : Γ(Y.variety.X, ⊤), a ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧
            ∃ (c : FractionRing Γ(Y.variety.X, ⊤)) (m : Fin r → ℤ), c ≠ 0 ∧
              let B := Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
                {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}
              AddMonoidAlgebra.single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) ∧
              Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')) =
                Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}) ∧
              (∃ (c' : FractionRing Γ(Y.variety.X, ⊤)) (m' : Fin r → ℤ), c' ≠ 0 ∧ AddMonoidAlgebra.single m' c' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i') ∧
                Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')) =
                  Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i') : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m'})) ∧
              (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪
                  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i'))) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) =
                (fun x => AddMonoidAlgebra.single 0 x) ''
                  (Algebra.adjoin k ((φ₁ '' (C n i : Set K)) ∪ φ₂ '' (C n i' : Set K) ∪ B) :
                    Set (FractionRing Γ(Y.variety.X, ⊤))) ∧
              (∀ l : Fin sz,
                _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')))
                  ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) '' zG i l) =
                _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')))
                  ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) '' zG i' l)) ∧
              (∀ D : Fin r,
                _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')))
                  ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) ''
                    ((fun x : Rg i => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (Rg i) (cπ i) (nπ i) : Set (Rg i)))) =
                _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')))
                  ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) ''
                    ((fun x : Rg i' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (Rg i') (cπ i') (nπ i') : Set (Rg i'))))) ∧
              (∃ ψ : Rg i →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i), (∀ x : Rg i, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) =
                AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) ∧ ψ.Flat) ∧
              ∃ ψ' : Rg i' →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i'), (∀ x : Rg i', ((ψ' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) =
                AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) ∧ ψ'.Flat)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartDataAt {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X)
    (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (CI : ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), ℕ → Ideal C) : Prop :=
  ∃ (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
      (r : ℕ) (cidx : Fin r ↪ ℕ) (Rg : ℕ → Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
      (sz : ℕ) (zG : ℕ → Fin sz → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
      (cπ : ℕ → FractionRing Γ(W.variety.X, ⊤)) (nπ : ℕ → Fin r → ℤ) (τ : ℕ → Fin r → FractionRing Γ(W.variety.X, ⊤)),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartSkeletonAt R W _hW w 𝔞 CI n mc gens par r cidx Rg sz zG cπ nπ τ ∧
    ∀ i < mc n, ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) =
        (fun x => AddMonoidAlgebra.single 0 x) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i : Set (FractionRing Γ(W.variety.X, ⊤)))) ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant (Rg i) (zG i) (cπ i) (nπ i) (τ i) Finset.univ (fun _ => ∅)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsGradedChartDataEverywhere (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X), R.IsGenericUnresolvedPoint V ξ →
    ∃ (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (_ : IsDomain Γ(W.variety.X, ⊤)) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (_ : a.morphism w = ξ)
      (𝔞 : Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartDataAt R W hW w 𝔞 (CI k s j R W)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartDataGivesChainPresentation (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : Prop := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsGradedChartDataEverywhere CI → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsChainPresentationEverywhere CI

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
