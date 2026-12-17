import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.GeneratorListsOfIdeals
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.RadicalCuts
import Desingularization.FunctorialResolution.LaurentCharts.ColonIdealsAndNormality
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.CanonicalBodiesAndHomogeneousIdeals
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedChartProperties
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.SquareRootClosedness
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.GoodnessAlongPipes
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapTheorems
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.GeneratorListsSpan (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ) : Prop :=
  (La ≠ [] ∧ (∀ x ∈ La, x ≠ 0) ∧ Ideal.span {x | x ∈ La} = G.baseIdeal) ∧
  (Ls ≠ [] ∧ (∀ x ∈ Ls, x ≠ 0) ∧ Ideal.span {x | x ∈ Ls} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) ∧
  (Lb ≠ [] ∧ (∀ x ∈ Lb, x ≠ 0) ∧ Ideal.span {x | x ∈ Lb} = G.chartIdeal) ∧
  (Le ≠ [] ∧ (∀ x ∈ Le, x ≠ 0) ∧ Ideal.span {x | x ∈ Le} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e) ∧
  (↑(G.baseIdeal ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e) : Set Γ(W.variety.X, ⊤)) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet G.chartIdeal ∧
  (G.chartIdeal : Set Γ(W.variety.X, ⊤)) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (G.baseIdeal ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainOfCharts (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X)
    (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ) : Prop :=
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  let ι : A →ₐ[A] K := Algebra.ofId _ _
  let C := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par
  let Sj : Ideal A := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W
  (∀ t < 5, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length) ∧
  (∀ t < 5, ∀ i < mc t, ∀ l < (gens t i).length, ∃ i' < mc (t + 1), par t i' = (i, l)) ∧
  (∀ t, 2 ≤ t → t < 5 → ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ C t i ∧ g ∈ nonZeroDivisors K) ∧
  (∃ e : ℕ, ∀ t, 2 ≤ t → t < 5 → ∀ i < mc t, ∀ a ∈ Sj ^ e, ι a ∈ Submodule.span (C t i) {g | g ∈ gens t i}) ∧
  (∀ t, 2 ≤ t → t < 5 → ∀ i < mc t, ∀ i' < mc t,
    Submodule.span (Algebra.adjoin A ((C t i : Set K) ∪ C t i')) {g | g ∈ gens t i} =
      Submodule.span (Algebra.adjoin A ((C t i : Set K) ∪ C t i')) {g | g ∈ gens t i'}) ∧
  (∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
    ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w →
    b₂.morphism y = w → ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.variety.X, ⊤)),
      (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
      (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
      ∀ t, 2 ≤ t → t < 5 → ∀ i < mc t, ∀ i' < mc t, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
        ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C t i : Set K)) ∪ φ₂ '' (C t i' : Set K)))
          (φ₁ '' {g | g ∈ gens t i})).restrictScalars Γ(Y.variety.X, ⊤))
        ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C t i : Set K)) ∪ φ₂ '' (C t i' : Set K)))
          (φ₂ '' {g | g ∈ gens t i'})).restrictScalars Γ(Y.variety.X, ⊤)))

structure _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (K : Type u) [Field K] (k : Type u) [Field k] [Algebra k K] (r : ℕ) : Type u where
  baseAlgebra : Subalgebra k K
  boundaryEquation : Fin r → K
  firstGenerators : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
  firstCoeff : K
  firstDegree : Fin r → ℤ
  secondGenerators : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
  secondCoeff : K
  secondDegree : Fin r → ℤ
  uniformizerCoeff : K
  uniformizerDegree : Fin r → ℤ
  baseUniformizerCoeff : K
  baseUniformizerDegree : Fin r → ℤ
  localizingElement : K

section

variable {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ} (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k' r)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum.inverseBoundaryEquation : Fin r → K := fun D => (d.boundaryEquation D)⁻¹

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum.laurentChart : Subalgebra k' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart d.baseAlgebra d.boundaryEquation

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum.blowupChart : Subalgebra k' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart d.baseAlgebra d.boundaryEquation d.firstGenerators d.firstCoeff d.firstDegree d.secondGenerators d.secondCoeff d.secondDegree

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum.chart : Subalgebra k' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted d.blowupChart d.localizingElement 0

end

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ} {A : Type u} [CommRing A]
    [Algebra A K] (O : Subalgebra k' K) (l : Fin r → K) (Sj : Ideal A) : Prop :=
  (∀ x : K, IsIntegral O x → x ∈ O) ∧
  ∃ (hS : ∀ a ∈ Sj, algebraMap A K a ∈ O) (hl : ∀ D, l D ∈ O),
    ∀ (P : Ideal O) [P.IsPrime], (∃ a, ∃ ha : a ∈ Sj, (⟨_, hS a ha⟩ : O) ∉ P) →
      IsRegularLocalRing (Localization.AtPrime P) ∧
      ∃ (m : ℕ) (z : Fin m → Localization.AtPrime P),
        Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
        ringKrullDim (Localization.AtPrime P) = m ∧
        ∃ σ : {D : Fin r // ¬ IsUnit (algebraMap O (Localization.AtPrime P) ⟨l D, hl D⟩)} → Fin m,
          Function.Injective σ ∧ ∀ D, algebraMap O (Localization.AtPrime P) ⟨l D.1, hl D.1⟩ = z (σ D)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (Cn : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) : Prop :=
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  let Sj : Ideal A := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart d.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank)) = (fun x => single 0 x) '' (Cn : Set K) ∧
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C d.chart d.inverseBoundaryEquation ∧
  (∀ D, d.boundaryEquation D ≠ 0) ∧ (∀ g ∈ d.firstGenerators, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) ∧ (∀ g ∈ d.secondGenerators, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) ∧ d.firstGenerators.Finite ∧ d.secondGenerators.Finite ∧
  d.baseAlgebra.FG ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra d.baseAlgebra ∧
  d.firstCoeff ≠ 0 ∧ (single d.firstDegree d.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) ∈ d.firstGenerators ∧ d.firstGenerators ⊆ d.laurentChart ∧
  d.secondCoeff ≠ 0 ∧ (single d.secondDegree d.secondCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) ∈ d.secondGenerators ∧ d.secondGenerators ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree ∧
  (∀ a ∈ Sj, ∃ (N : ℕ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank), h ∈ d.blowupChart ∧ (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) ^ N = single d.firstDegree d.firstCoeff * h) ∧
  (∀ a ∈ Sj, ∃ (N : ℕ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank), h ∈ d.blowupChart ∧ (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) ^ N = single d.secondDegree d.secondCoeff * h) ∧
  d.uniformizerCoeff ≠ 0 ∧ d.baseUniformizerCoeff ≠ 0 ∧
  (∃ hπ : (single d.uniformizerDegree d.uniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) ∈ d.chart, Ideal.span {(⟨_, hπ⟩ : d.chart)} =
    (Ideal.span {x : d.chart | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) = single 0 (algebraMap A K a)}).radical) ∧
  (single d.baseUniformizerDegree d.baseUniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) ∈ d.laurentChart ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical d.laurentChart Sj d.baseUniformizerCoeff d.baseUniformizerDegree ∧
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter d.baseAlgebra d.boundaryEquation Sj ∧
  (∃ f ∈ G.chartIdeal, algebraMap A K f ≠ 0 ∧ ∀ g ∈ G.chartIdeal, algebraMap A K g * (algebraMap A K f)⁻¹ ∈ Cn) ∧
  ∃ (t : K) (ht : t ∈ Cn), t ≠ 0 ∧
    Submodule.span Cn (algebraMap A K '' (G.baseIdeal : Set A)) = Submodule.span Cn {t} ∧
    (∀ D, ∃ hℓ : (d.inverseBoundaryEquation D)⁻¹ ∈ Cn,
      (G.componentIdeal D).map (algebraMap A Cn) = Ideal.span {(⟨t, ht⟩ : Cn) ^ G.degree * ⟨_, hℓ⟩}) ∧
  (∀ x : A, algebraMap A K x ∈ d.baseAlgebra) ∧
  d.localizingElement ≠ 0 ∧ (single 0 d.localizingElement : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) ∈ d.blowupChart ∧ (single d.uniformizerDegree d.uniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank) ∈ d.blowupChart

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairCompatible {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ} (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k' r) : Prop :=
  (∃ c ci c' ci' : K, c ∈ d.baseAlgebra ∧ c * ci = 1 ∧ c' ∈ d'.baseAlgebra ∧ c' * ci' = 1 ∧
    Algebra.adjoin k' ((d.baseAlgebra : Set K) ∪ d'.baseAlgebra) = Algebra.adjoin k' ((d.baseAlgebra : Set K) ∪ {ci}) ∧
    Algebra.adjoin k' ((d'.baseAlgebra : Set K) ∪ d.baseAlgebra) = Algebra.adjoin k' ((d'.baseAlgebra : Set K) ∪ {ci'})) ∧
  (∀ D, d.boundaryEquation D / d'.boundaryEquation D ∈ Algebra.adjoin k' ((d.baseAlgebra : Set K) ∪ d'.baseAlgebra) ∧
    d'.boundaryEquation D / d.boundaryEquation D ∈ Algebra.adjoin k' ((d.baseAlgebra : Set K) ∪ d'.baseAlgebra)) ∧
  Submodule.span (Algebra.adjoin k' ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ d'.laurentChart)) d.firstGenerators =
    Submodule.span (Algebra.adjoin k' ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ d'.laurentChart)) d'.firstGenerators ∧
  Submodule.span (Algebra.adjoin k' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree)) d.secondGenerators =
    Submodule.span (Algebra.adjoin k' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree)) d'.secondGenerators

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePairCompatible {s : ℕ} (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsDomain Γ(W.variety.X, ⊤)] [IsDomain Γ(Y.variety.X, ⊤)]
    (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)) (a : Γ(Y.variety.X, ⊤)) {r : ℕ}
    (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k r) : Prop :=
  let B := Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
    {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}
  let O₁ := Algebra.adjoin k ((φ₁ '' (d.baseAlgebra : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ B)
  let O₂ := Algebra.adjoin k ((φ₂ '' (d'.baseAlgebra : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ B)
  let l₁ := fun D => φ₁ (d.boundaryEquation D)
  let l₂ := fun D => φ₂ (d'.boundaryEquation D)
  let Gn₁ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ '' d.firstGenerators
  let Gn₂ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ '' d'.firstGenerators
  let GJ₁ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ '' d.secondGenerators
  let GJ₂ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ '' d'.secondGenerators
  (∃ c₀ ci₀ c₀' ci₀' : FractionRing Γ(Y.variety.X, ⊤), c₀ ∈ O₁ ∧ c₀ * ci₀ = 1 ∧ c₀' ∈ O₂ ∧ c₀' * ci₀' = 1 ∧
    Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂) =
      Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {ci₀}) ∧
    Algebra.adjoin k ((O₂ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₁) =
      Algebra.adjoin k ((O₂ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {ci₀'})) ∧
  (∀ D, l₁ D / l₂ D ∈ Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂) ∧
    l₂ D / l₁ D ∈ Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂)) ∧
  Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₁ l₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₂ l₂)) Gn₁ =
    Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₁ l₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₂ l₂)) Gn₂ ∧
  Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₁ l₁) Gn₁ (φ₁ d.firstCoeff) d.firstDegree : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₂ l₂) Gn₂ (φ₂ d'.firstCoeff) d'.firstDegree)) GJ₁ =
    Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₁ l₁) Gn₁ (φ₁ d.firstCoeff) d.firstDegree : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₂ l₂) Gn₂ (φ₂ d'.firstCoeff) d'.firstDegree)) GJ₂ ∧
  ∃ v ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B d.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B d'.chart),
    ∃ v' ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B d.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B d'.chart),
      AddMonoidAlgebra.single d.uniformizerDegree (φ₁ d.uniformizerCoeff) = v * AddMonoidAlgebra.single d'.uniformizerDegree (φ₂ d'.uniformizerCoeff) ∧
      AddMonoidAlgebra.single d'.uniformizerDegree (φ₂ d'.uniformizerCoeff) = v' * AddMonoidAlgebra.single d.uniformizerDegree (φ₁ d.uniformizerCoeff)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainConstruction (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N : ℕ)
    (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (dat : ℕ → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) : Prop :=
  gens 0 0 = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls ∧ mc 0 = 1 ∧ mc 1 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length ∧
  (∀ i < mc 1, par 0 i = (0, i) ∧ gens 1 i = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i) ∧
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainOfCharts R W G.isAffine w mc gens par ∧
  (∀ i < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par 5 i) (dat i)) ∧
  (∀ i < mc 5, ∀ i' < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairCompatible (dat i) (dat i')) ∧
  ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
    ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
    ∀ (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
      (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
      (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
      ∀ i < mc 5, ∀ i' < mc 5, ∃ a : Γ(Y.variety.X, ⊤), a ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePairCompatible W Y φ₁ φ₂ a (dat i) (dat i')

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.HasUniformizerDivisibility {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ} {A : Type u} [CommRing A]
    [Algebra A K] (Cn : Subalgebra A K) (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k' r) : Prop :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsSquareRootClosedAwayFromMonomial d.baseAlgebra d.boundaryEquation d.baseUniformizerCoeff d.baseUniformizerDegree ∧
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower d.blowupChart d.firstCoeff d.firstDegree d.baseUniformizerCoeff d.baseUniformizerDegree ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower d.blowupChart d.secondCoeff d.secondDegree d.baseUniformizerCoeff d.baseUniformizerDegree ∧
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower d.chart d.uniformizerCoeff d.uniformizerDegree d.baseUniformizerCoeff d.baseUniformizerDegree ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower d.chart d.baseUniformizerCoeff d.baseUniformizerDegree d.uniformizerCoeff d.uniformizerDegree ∧
  IsIntegrallyClosed Cn ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra Cn

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.LaurentChartRegularOffUniformizer {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ} (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k' r) : Prop :=
  ∃ hπ'Y : (single d.baseUniformizerDegree d.baseUniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.laurentChart,
    ∀ (P : Ideal d.laurentChart) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal d.laurentChart P → (⟨_, hπ'Y⟩ : d.laurentChart) ∉ P →
      IsRegularLocalRing (Localization.AtPrime P)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairUniformizersAssociated {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ} (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k' r) : Prop :=
  ∃ v v' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, v ∈ Algebra.adjoin k' ((d.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ d'.chart) ∧
    v' ∈ Algebra.adjoin k' ((d.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ d'.chart) ∧
    (single d.uniformizerDegree d.uniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = v * single d'.uniformizerDegree d'.uniformizerCoeff ∧ (single d'.uniformizerDegree d'.uniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = v' * single d.uniformizerDegree d.uniformizerCoeff

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ) : Prop :=
  _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain G.baseIdeal (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C ∧ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts G.baseIdeal C ∧ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainIsCanonical R W w C ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C ∧
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.GeneratorListsSpan R W G La Ls Lb Le N e

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainConstructionExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e →
      ∃ (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
        (dat : ℕ → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainConstruction R W G C La Ls Lb Le N mc gens par dat

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.UniformizerDivisibilityOfConstruction : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e →
      ∀ (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
        (dat : ℕ → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainConstruction R W G C La Ls Lb Le N mc gens par dat →
        ∀ i < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.HasUniformizerDivisibility (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par 5 i) (dat i)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.LaurentChartRegularOfConstruction : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e →
      ∀ (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
        (dat : ℕ → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainConstruction R W G C La Ls Lb Le N mc gens par dat →
        ∀ i < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.LaurentChartRegularOffUniformizer (dat i)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairUniformizersOfConstruction : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e →
      ∀ (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
        (dat : ℕ → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainConstruction R W G C La Ls Lb Le N mc gens par dat →
        ∀ i < mc 5, ∀ i' < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairUniformizersAssociated (dat i) (dat i')

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.OverlapsLocalize : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (h h' : K),
    h ≠ 0 → h' ≠ 0 → (single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R → (single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R' →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R R' → _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R' R → _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R → _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R' →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R h 0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' h' 0) ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' h' 0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R h 0) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R h 0) ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' h' 0)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.CanonicalPairsLocalize : Prop :=
  ∀ (k : Type u) [Field k] (s : ℕ) (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)]
    [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
    (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
    (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
    ∀ (a : Γ(Y.variety.X, ⊤)), a ≠ 0 → ∀ (r : ℕ) (R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
      (C C' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (sz : ℕ)
      (zG zG' : Fin sz → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) (cπ cπ' : FractionRing Γ(W.variety.X, ⊤))
      (nπ nπ' : Fin r → ℤ) (O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l l' : Fin r → FractionRing Γ(W.variety.X, ⊤))
      (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) (cn cn' : FractionRing Γ(W.variety.X, ⊤)) (nn nn' : Fin r → ℤ)
      (GJ GJ' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) (cJ cJ' : FractionRing Γ(W.variety.X, ⊤)) (nJ nJ' : Fin r → ℤ)
      (h h' : FractionRing Γ(W.variety.X, ⊤)),
    R = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) h 0 → R' = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ') h' 0 →
    h ≠ 0 → h' ≠ 0 → AddMonoidAlgebra.single 0 h ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ →
    AddMonoidAlgebra.single 0 h' ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ' →
    (∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ O) →
    (∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ O') →
    (∀ D, l D ≠ 0) → (∀ D, l' D ≠ 0) → cn ≠ 0 → cn' ≠ 0 →
    AddMonoidAlgebra.single nn cn ∈ Gn → AddMonoidAlgebra.single nn' cn' ∈ Gn' → cJ ≠ 0 → cJ' ≠ 0 →
    AddMonoidAlgebra.single nJ cJ ∈ GJ → AddMonoidAlgebra.single nJ' cJ' ∈ GJ' →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R' →
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set (FractionRing Γ(W.variety.X, ⊤))) →
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (C' : Set (FractionRing Γ(W.variety.X, ⊤))) →
    cπ ≠ 0 → cπ' ≠ 0 → AddMonoidAlgebra.single nπ cπ ∈ R → AddMonoidAlgebra.single nπ' cπ' ∈ R' →
    (∀ l, zG l = {AddMonoidAlgebra.single nπ cπ}) → (∀ l, zG' l = {AddMonoidAlgebra.single nπ' cπ'}) →
    let B := Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
      {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}
    let O₁ := Algebra.adjoin k ((φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ B)
    let O₂ := Algebra.adjoin k ((φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ B)
    let l₁ := fun D => φ₁ (l D)
    let l₂ := fun D => φ₂ (l' D)
    let Gn₁ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ '' Gn
    let Gn₂ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ '' Gn'
    let GJ₁ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ '' GJ
    let GJ₂ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ '' GJ'
    ∀ (c₀ ci₀ c₀' ci₀' : FractionRing Γ(Y.variety.X, ⊤)), c₀ ∈ O₁ → c₀ * ci₀ = 1 → c₀' ∈ O₂ → c₀' * ci₀' = 1 →
    Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂) =
      Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {ci₀}) →
    Algebra.adjoin k ((O₂ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₁) =
      Algebra.adjoin k ((O₂ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {ci₀'}) →
    (∀ D, l₁ D / l₂ D ∈ Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂) ∧
      l₂ D / l₁ D ∈ Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂)) →
    Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₁ l₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₂ l₂)) Gn₁ =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₁ l₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₂ l₂)) Gn₂ →
    Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₁ l₁) Gn₁ (φ₁ cn) nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₂ l₂) Gn₂ (φ₂ cn') nn')) GJ₁ =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₁ l₁) Gn₁ (φ₁ cn) nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O₂ l₂) Gn₂ (φ₂ cn') nn')) GJ₂ →
    (∃ v ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R'),
      ∃ v' ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R'),
        AddMonoidAlgebra.single nπ (φ₁ cπ) = v * AddMonoidAlgebra.single nπ' (φ₂ cπ') ∧
        AddMonoidAlgebra.single nπ' (φ₂ cπ') = v' * AddMonoidAlgebra.single nπ (φ₁ cπ)) →
    (∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) (φ₁ cπ) nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R)
      (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ ''
        ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R)))) →
    (∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') (φ₂ cπ') nπ' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R')
      (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ ''
        ((fun x : R' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R' cπ' nπ' : Set R')))) →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangedChartsOverlap W Y φ₁ φ₂ a R R' C C' zG zG' cπ cπ' nπ nπ'

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePart (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (mc : ℕ → ℕ)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ) (r : ℕ)
    (Rg : ℕ → Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) (cπ : ℕ → FractionRing Γ(W.variety.X, ⊤))
    (nπ : ℕ → Fin r → ℤ) : Prop :=
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  let ι : A →ₐ[A] K := Algebra.ofId _ _
  let C := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par
  let zG : ℕ → Fin 1 → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := fun i _ => {single (nπ i) (cπ i)}
  ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
    ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
    ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.variety.X, ⊤)),
      (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
      (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
      ∀ i < mc 5, ∀ i' < mc 5, ∃ a : Γ(Y.variety.X, ⊤), a ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧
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
              (Algebra.adjoin k ((φ₁ '' (C 5 i : Set K)) ∪ φ₂ '' (C 5 i' : Set K) ∪ B) :
                Set (FractionRing Γ(Y.variety.X, ⊤))) ∧
          (∀ l : Fin 1,
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')))
              ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) '' zG i l) =
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')))
              ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) '' zG i' l)) ∧
          ∀ D : Fin r,
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')))
              ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) ''
                ((fun x : Rg i => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (Rg i) (cπ i) (nπ i) : Set (Rg i)))) =
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (Rg i')))
              ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) ''
                ((fun x : Rg i' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (Rg i') (cπ i') (nπ i') : Set (Rg i'))))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePartOfConstruction : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e →
      ∀ (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
        (dat : ℕ → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainConstruction R W G C La Ls Lb Le N mc gens par dat →
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePart R W w mc gens par G.rank (fun i => (dat i).chart) (fun i => (dat i).uniformizerCoeff) (fun i => (dat i).uniformizerDegree)

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
