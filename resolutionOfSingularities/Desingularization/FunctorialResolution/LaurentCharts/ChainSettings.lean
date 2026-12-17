import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.PolynomialityOfCharts
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
  {x | x ∈ R ∧ ∀ i : Fin C.chartCount, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R : Set _)) ∪ C.chartAlgebra i))
    (Set.range (C.centerGenerator i))}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
  {x | x ∈ S ∧ ∀ (i : Fin C.chartCount) (l : Fin (C.centerCount i)), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈
    Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set _)) ∪ C.secondChartAlgebra i l)) (Set.range (C.jetGenerator i l))}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (I : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (FractionRing A) :=
  {z | single 0 z ∈ Submodule.span R (Set.image2 (· * ·) I I)}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (h : FractionRing A) :
    Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
  Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ {single 0 h⁻¹})

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (τ : Fin r → FractionRing A) : Prop :=
  ∃ (i : Fin C.chartCount) (l' : Fin (C.centerCount i)) (g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction g ∧ g ∈ C.secondChartAlgebra i l' ∧
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹})) τ ∧
    ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈ Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹})

end

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart {A : Type u} [CommRing A] [IsDomain A] (La Ls Lb Le : List A) (N i₁ l₁ : ℕ) :
    Subalgebra A (FractionRing A) :=
  _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls i₁ : Set (FractionRing A)) {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁}
    ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)) : Prop :=
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  let Sj : Ideal A := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W
  (∃ (c s' α : A) (δ : Fin G.rank → A) (Of : Subalgebra k K) (φ : K),
    c ≠ 0 ∧ s' ≠ 0 ∧ α ≠ 0 ∧ (∀ D, δ D ≠ 0) ∧ c ∈ G.chartIdeal ^ 1 * Sj ^ 1 ∧ s' ∈ Sj ∧ α ∈ G.baseIdeal ^ G.degree ∧
    (∀ D, δ D ∈ G.componentIdeal D) ∧
    _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (G.chartIdeal ^ 1 * Sj ^ 1) G.baseIdeal Sj G.componentIdeal G.degree 1 c s' α δ ⊆ Of ∧
    (∀ x ∈ Of, IsIntegral (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (G.chartIdeal ^ 1 * Sj ^ 1) G.baseIdeal Sj G.componentIdeal G.degree 1 c s' α δ)) x) ∧
    φ ∈ Of ∧ φ ≠ 0 ∧ O = Algebra.adjoin k ((Of : Set K) ∪ {φ⁻¹}) ∧
    ∀ D, l D = algebraMap A K (δ D) / algebraMap A K α) ∧
  (∀ D, l D ≠ 0) ∧ O.FG ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter O l Sj ∧
  (∃ f ∈ G.chartIdeal, algebraMap A K f ≠ 0 ∧ ∀ g ∈ G.chartIdeal, algebraMap A K g * (algebraMap A K f)⁻¹ ∈ O) ∧
  ∃ t : K, t ∈ O ∧ t ≠ 0 ∧
    Submodule.span O (algebraMap A K '' (G.baseIdeal : Set A)) = Submodule.span O {t} ∧
    ∀ D, l D ∈ O ∧ Submodule.span O (algebraMap A K '' (G.componentIdeal D : Set A)) = Submodule.span O {t ^ G.degree * l D}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsGluedSecondGeneratorSet (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤)))
    (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) : Prop :=
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  Gn.Finite ∧ Gn.Nonempty ∧ (∀ g ∈ Gn, ∃ (n : Fin G.rank → ℤ) (c : K), c ≠ 0 ∧ g = single n c) ∧
  Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
  (Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∧
  (∃ e : ℕ, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e, single 0 (algebraMap A K a) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn) ∧
  ∀ (n : Fin G.rank → ℤ) (c : K), single n c ∈ Gn → c ≠ 0 → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn c n) (fun D => (l D)⁻¹)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (O₂ : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (L : List (FractionRing Γ(W.variety.X, ⊤))) : Prop :=
  let K := FractionRing Γ(W.variety.X, ⊤)
  ∃ (n : ℕ) (f b : Fin n → K) (O : Fin n → Subalgebra k K) (l : Fin n → Fin G.rank → K),
    (∀ q, f q ∈ O₂ ∧ b q ∈ O₂) ∧ ∑ q, b q * f q = 1 ∧
    (∀ q, O q = Algebra.adjoin k ((O₂ : Set K) ∪ {(f q)⁻¹})) ∧ (∀ q, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G (O q) (l q)) ∧
    ∀ q, (Submodule.span (O q) {g | g ∈ L} : Set K) = _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (C3 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) (cn : FractionRing Γ(W.variety.X, ⊤)) (nn : Fin G.rank → ℤ) : Prop :=
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l ∧ Gn.Finite ∧ (∀ g ∈ Gn, ∃ (n : Fin G.rank → ℤ) (c : K), c ≠ 0 ∧ g = single n c) ∧ Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
  cn ≠ 0 ∧ single nn cn ∈ Gn ∧
  Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn =
    Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))) ∧
  (∃ e : ℕ, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e, single 0 (algebraMap A K a) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn) ∧
  _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (fun D => (l D)⁻¹) ∧
  (fun x => single 0 x) '' (C3 : Set K) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (C3 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (L : List (FractionRing Γ(W.variety.X, ⊤))) : Prop :=
  let K := FractionRing Γ(W.variety.X, ⊤)
  ∃ (O : Subalgebra k K) (l : Fin G.rank → K) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K G.rank)) (cn : K) (nn : Fin G.rank → ℤ),
    _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3 O l Gn cn nn ∧
    ∃ (n : ℕ) (h b : Fin n → K), (∀ p, h p ∈ C3 ∧ b p ∈ C3) ∧ ∑ p, b p * h p = 1 ∧
      ∀ p, (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set K) ∪ {(h p)⁻¹})) {g | g ∈ L} : Set K) =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (h p)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (h p)))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) : Prop :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G d.baseAlgebra d.boundaryEquation ∧
  d.firstCoeff ≠ 0 ∧ single d.firstDegree d.firstCoeff ∈ d.firstGenerators ∧ d.firstGenerators ⊆ d.laurentChart ∧ d.secondCoeff ≠ 0 ∧ single d.secondDegree d.secondCoeff ∈ d.secondGenerators ∧
  d.secondGenerators ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree ∧
  Submodule.span d.laurentChart d.firstGenerators = Submodule.span d.laurentChart (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C d.laurentChart) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C d.laurentChart)) ∧
  Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree) d.secondGenerators = Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree)
    (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree)))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) : Prop :=
  ∃ (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ), _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCanonicalPair (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) [IsDomain Γ(W.variety.X, ⊤)]
    (X X' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤))) : Prop :=
  let K := FractionRing Γ(W.variety.X, ⊤)
  let ι : Γ(W.variety.X, ⊤) →ₐ[Γ(W.variety.X, ⊤)] K := Algebra.ofId _ _
  ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
    ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w → ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.variety.X, ⊤)),
      (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
      (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
      _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
        ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (X : Set K)) ∪ φ₂ '' (X' : Set K)))
          (φ₁ '' {g | g ∈ L})).restrictScalars Γ(Y.variety.X, ⊤))
        ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (X : Set K)) ∪ φ₂ '' (X' : Set K)))
          (φ₂ '' {g | g ∈ L'})).restrictScalars Γ(Y.variety.X, ⊤))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondChartsCoveredByAdmissible : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e →
      ∀ i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length, ∀ l₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).length,
        ∃ (n : ℕ) (f b : Fin n → FractionRing Γ(W.variety.X, ⊤)) (O : Fin n → Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin n → Fin G.rank → FractionRing Γ(W.variety.X, ⊤)),
          (∀ q, f q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁ ∧ b q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁) ∧ ∑ q, b q * f q = 1 ∧
          (∀ q, O q = Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {(f q)⁻¹})) ∧
          ∀ q, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G (O q) (l q)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GluedSecondGeneratorsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C →
      ∀ (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l →
        ∃ Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsGluedSecondGeneratorSet R W G C O l Gn

def _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondStepChartsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e →
      ∀ i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length, ∀ l₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).length,
      ∀ (n : ℕ) (f b : Fin n → FractionRing Γ(W.variety.X, ⊤)) (O : Fin n → Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin n → Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
        (Gn : Fin n → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)),
        (∀ q, f q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁ ∧ b q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁) → ∑ q, b q * f q = 1 →
        (∀ q, O q = Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {(f q)⁻¹})) →
        (∀ q, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G (O q) (l q)) → (∀ q, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsGluedSecondGeneratorSet R W G C (O q) (l q) (Gn q)) →
        ∃ L : List (FractionRing Γ(W.variety.X, ⊤)), L ≠ [] ∧ (∀ g ∈ L, g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁ ∧ g ≠ 0) ∧
          (∃ e' : ℕ, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈
            Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁) {g | g ∈ L}) ∧
          _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁) L ∧
          ∀ idx < L.length, ∃ (O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)) (Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) (cn : FractionRing Γ(W.variety.X, ⊤))
            (nn : Fin G.rank → ℤ),
            _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedBlowupChart La Ls Lb Le N i₁ l₁ : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L} (L.getD idx 1)) O' l' Gn' cn nn

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ThirdStepChartsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C →
      ∀ (C3 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank))
        (cn : FractionRing Γ(W.variety.X, ⊤)) (nn : Fin G.rank → ℤ), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3 O l Gn cn nn →
        ∃ L : List (FractionRing Γ(W.variety.X, ⊤)), L ≠ [] ∧ (∀ g ∈ L, g ∈ C3 ∧ g ≠ 0) ∧
          (∃ e' : ℕ, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈ Submodule.span C3 {g | g ∈ L}) ∧
          _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3 L ∧
          ∀ idx < L.length, ∃ H : List (FractionRing Γ(W.variety.X, ⊤)), H ≠ [] ∧
            (∀ h ∈ H, h ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L} (L.getD idx 1) ∧ h ≠ 0) ∧
            (1 : FractionRing Γ(W.variety.X, ⊤)) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L} (L.getD idx 1)) {h | h ∈ H} ∧
            ∀ q < H.length, ∃ d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank,
              _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L} (L.getD idx 1) : Set (FractionRing Γ(W.variety.X, ⊤)))
                {h | h ∈ H} (H.getD q 1)) d ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d

def _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedListsSpanOverlap : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C →
      (∀ (O₂ O₂' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤))), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂ L → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂' L' →
        Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((O₂ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O₂')) {g | g ∈ L} =
          Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((O₂ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O₂')) {g | g ∈ L'}) ∧
      ∀ (C3 C3' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤))), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3 L → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3' L' →
        Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3')) {g | g ∈ L} =
          Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3')) {g | g ∈ L'}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedChartsAreCanonical : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C →
      (∀ (O₂ O₂' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤))), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂ L → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂' L' →
        _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCanonicalPair R W w O₂ O₂' L L') ∧
      (∀ (C3 C3' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤))), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3 L → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3' L' →
        _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCanonicalPair R W w C3 C3' L L') ∧
      ∀ (Cn Cn' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn' d' → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d' →
        ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
          ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
          ∀ (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
            (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
            (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
            ∃ a : Γ(Y.variety.X, ⊤), a ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePairCompatible W Y φ₁ φ₂ a d d'

def _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedChartDataArePaired : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C →
      ∀ d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d' → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairCompatible d d'

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
