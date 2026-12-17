import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsChartChain (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)]
    (w : W.variety.X)
    (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (ColIdeal : ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), ℕ → Ideal C) (n : ℕ) (mc : ℕ → ℕ)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ)) : Prop :=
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

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chainAt_iff_exists_isChartChain (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)]
    (w : W.variety.X)
    (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (CI : ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), ℕ → Ideal C) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainPresentationAt R W hW w 𝔞 CI ↔ ∃ (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤)))
      (par : ℕ → ℕ → ℕ × ℕ) (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ)),
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsChartChain R W hW w 𝔞 CI n mc gens par col NC :=
  Iff.rfl

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) : R.localStage W w ⟶ W.variety.X :=
  R.localStageToSpecStalk W w ≫ W.variety.X.fromSpecStalk w

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (𝔟 : Ideal Γ(W.variety.X, ⊤)) :
    (R.localStage W w).IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop 𝔟).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) : R.localStage W w ⟶ (R.tower W).Y j :=
  pullback.fst _ _

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj : Scheme.{u}}
    (ν : Nj ⟶ (R.tower W).Y j) : pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) ⟶ R.localStage W w :=
  pullback.snd _ _

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj : Scheme.{u}}
    (ν : Nj ⟶ (R.tower W).Y j) : pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) ⟶ Nj :=
  pullback.fst _ _

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localizedPushforwardIdeal (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj : Scheme.{u}}
    (ν : Nj ⟶ (R.tower W).Y j) (K2 : Nj.IdealSheafData) (t : ℕ) : (R.localStage W w).IdealSheafData :=
  (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)) ^ t * K2.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)).map (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) : Set (R.localStage W w) :=
  R.localStageToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.variety.X.presheaf.stalk w)}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsFirstStage (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (m : ℕ) (Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (Nj Z : Scheme.{u})
    (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) (K2 KK₀ : Nj.IdealSheafData) (n' : ℕ) (c0 : Γ(W.variety.X, ⊤))
    (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z)) : Prop :=
  _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization ν ∧ _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞) ∧
  _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup σ K2 ∧ K2 = ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.tower W).p j)) ^ n' * KK₀ ∧
  (KK₀.support : Set Nj) ⊆ ((Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (ν ≫ (R.tower W).p j)).support ∧
  c0 ∈ nonZeroDivisors Γ(W.variety.X, ⊤) ∧ (0 < n' → c0 ∈ 𝔞) ∧ c0 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ∧
  (∀ z : Z, (σ ≫ ν ≫ (R.tower W).p j) z ⤳ w → IsRegularLocalRing (Z.presheaf.stalk z) ∧
    ∃ t ∈ nonZeroDivisors (Z.presheaf.stalk z),
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map ((σ ≫ ν ≫ (R.tower W).p j).appTop ≫ Z.presheaf.germ ⊤ z trivial).hom = Ideal.span {t}) ∧
  (∀ t : ℕ, _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localizedPushforwardIdeal R W w ν K2 t)) ∧
  (∀ i (hi : i < m), IsOpenImmersion (e i hi)) ∧ (∀ z : Z, ∃ i, ∃ hi : i < m, z ∈ Set.range (e i hi).base) ∧
  ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
    Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ (@Scheme.isoSpec W.variety.X hW).inv

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts {Z : Scheme.{u}} {A : Type u} [CommRing A] (m : ℕ) (Cn : ℕ → Subalgebra A (FractionRing A))
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing A)) (NC : Finset (ℕ ⊕ ℕ))
    (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z)) (c : ℕ) : Set Z :=
  {z | Sum.inr c ∈ NC ∧ ∃ i, ∃ hi : i < m, ∃ Q : Spec (CommRingCat.of (Cn i)), (e i hi).base Q = z ∧
    Ideal.span {x : Cn i | (x : FractionRing A) ∈ col i (Sum.inr c)} ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal}

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts_nonempty_finite {Z : Scheme.{u}} {A : Type u} [CommRing A] (m : ℕ) (Cn : ℕ → Subalgebra A (FractionRing A))
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing A)) (NC : Finset (ℕ ⊕ ℕ))
    (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z)) :
    {c | (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts m Cn col NC e c).Nonempty}.Finite :=
  ((NC.finite_toSet).preimage Sum.inr_injective.injOn).subset fun _ ⟨_, hz⟩ => hz.1

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
    (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) : Scheme.{u} :=
  pullback σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
    (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ ⟶ R.localStage W w :=
  pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
    (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ ⟶ Z :=
  pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalLocal (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}} (ν : Nj ⟶ (R.tower W).Y j)
    (σ : Z ⟶ Nj) (m : ℕ) (Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ))
    (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z)) (c : ℕ) : Set (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) :=
  _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts m Cn col NC e c

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}} (ν : Nj ⟶ (R.tower W).Y j)
    (σ : Z ⟶ Nj) (m : ℕ) (Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ))
    (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z)) (J : (R.localStage W w).IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) J) : R.LocalBlowupDatum W w :=
  ⟨J, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ, hJ, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalLocal R W w ν σ m Cn col NC e⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
