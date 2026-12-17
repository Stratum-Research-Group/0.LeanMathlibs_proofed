import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
open AlgebraicGeometry CategoryTheory

universe u

section

variable {k : Type u} [Field k]

structure _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)]
    (r : ℕ) where
  constants : Subalgebra A (FractionRing A)
  chart : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)
  numGeneratorSets : ℕ
  generatorSets : Fin numGeneratorSets → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)
  piCoefficient : FractionRing A
  piExponent : Fin r → ℤ
  weightTwoCoefficients : Fin r → FractionRing A
  divisorGenerators : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

noncomputable instance _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.instInhabitedChartNode (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra k (FractionRing A)] (r : ℕ) :
    Inhabited (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) :=
  ⟨{ constants := ⊥, chart := ⊥, numGeneratorSets := 0, generatorSets := Fin.elim0, piCoefficient := 1, piExponent := 0, weightTwoCoefficients := fun _ => 1, divisorGenerators := fun _ => ∅ }⟩

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (J : Ideal N.chart) : Ideal N.constants :=
  Ideal.span {x : N.constants | ∃ h : AddMonoidAlgebra.single 0 (x : FractionRing A) ∈ N.chart, (⟨_, h⟩ : N.chart) ∈ J}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (Dset : Finset (Fin r)) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) :
    Prop :=
  Dom N.constants ∧
  ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set (FractionRing A))) ∧
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField N.chart ∧
  (∀ D ∈ Dset, ∀ x ∈ N.divisorGenerators D, x = 0) ∧
  (∃ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent ∧
    ∀ (Q : Ideal N.constants) [Q.IsPrime], (Sj.map (algebraMap A N.constants) ≤ Q ↔ π₀ ∈ Q)) ∧
  (∀ D : Fin r, ∀ (Q : Ideal N.constants) [Q.IsPrime], ¬ Sj.map (algebraMap A N.constants) ≤ Q →
    (CI N.constants (cidx D) ≤ Q ↔
      (if D ∈ Dset then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D N.chart N.piCoefficient N.piExponent) else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D))) ≤ Q)) ∧
  (∀ D ∉ Dset, ∀ Q ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D))).minimalPrimes, ¬ Sj.map (algebraMap A N.constants) ≤ Q) ∧
  (∀ m : ℕ, m ∉ Set.range cidx → ∀ (Q : Ideal N.constants) [Q.IsPrime], Q.comap (algebraMap A N.constants) ≤ pw →
    ¬ CI N.constants m ≤ Q) ∧
  (∀ (Q : Ideal N.constants) [Q.IsPrime], Q.comap (algebraMap A N.constants) ≤ pw →
    (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
      IW.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
    (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
      Sj.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
    (IW.map (algebraMap A N.constants) ≤ Q → Sj.map (algebraMap A N.constants) ≤ Q ∨
      ∃ D : Fin r, CI N.constants (cidx D) ≤ Q))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) : Prop :=
  (∃ (c : FractionRing A) (m : Fin r → ℤ), c ≠ 0 ∧ AddMonoidAlgebra.single m c ∈ N.chart ∧
    Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart) =
      Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
  (∃ (c : FractionRing A) (m : Fin r → ℤ), c ≠ 0 ∧ AddMonoidAlgebra.single m c ∈ N'.chart ∧
    Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart) =
      Algebra.adjoin k ((N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
    (fun x => AddMonoidAlgebra.single 0 x) '' (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants) : Set _) ∧
  N.numGeneratorSets = N'.numGeneratorSets ∧
  (∀ (i : ℕ) (h : i < N.numGeneratorSets) (h' : i < N'.numGeneratorSets),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (N.generatorSets ⟨i, h⟩) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (N'.generatorSets ⟨i, h'⟩)) ∧
  (∀ D : Fin r, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (N.divisorGenerators D) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (N'.divisorGenerators D)) ∧
  (∀ D : Fin r, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart))
        ((fun x : N.chart => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D N.chart N.piCoefficient N.piExponent : Set N.chart)) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart))
        ((fun x : N'.chart => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D N'.chart N'.piCoefficient N'.piExponent : Set N'.chart)))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical {K' : Type u} [Field K'] [Algebra k K'] (φ₁ φ₂ : FractionRing A →+* K') (B : Set K')
    (N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) : Prop :=
  (∃ (c : K') (m : Fin r → ℤ), c ≠ 0 ∧ AddMonoidAlgebra.single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart ∧
    Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
  (∃ (c : K') (m : Fin r → ℤ), c ≠ 0 ∧ AddMonoidAlgebra.single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart ∧
    Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) =
    (fun x => AddMonoidAlgebra.single 0 x) ''
      (Algebra.adjoin k ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set (FractionRing A)) ∪ B) : Set K') ∧
  N.numGeneratorSets = N'.numGeneratorSets ∧
  (∀ (i : ℕ) (h : i < N.numGeneratorSets) (h' : i < N'.numGeneratorSets),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) '' N.generatorSets ⟨i, h⟩) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) '' N'.generatorSets ⟨i, h'⟩)) ∧
  (∀ D : Fin r,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) '' N.divisorGenerators D) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) '' N'.divisorGenerators D)) ∧
  (∀ D : Fin r,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) '' ((fun x : N.chart => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D N.chart N.piCoefficient N.piExponent : Set N.chart))) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) '' ((fun x : N'.chart => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D N'.chart N'.piCoefficient N'.piExponent : Set N'.chart)))) ∧
  (∃ ψ : N.chart →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart, (∀ x : N.chart, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) ∧ ψ.Flat) ∧
  (∃ ψ : N'.chart →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart, (∀ x : N'.chart, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) ∧ ψ.Flat)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (τ : Fin r → FractionRing A) (F : List (FractionRing A × (Fin r → ℤ))) :
    List (FractionRing A) :=
  F.map (fun p => p.1 ^ 2 * ∏ D : Fin r, τ D ^ (-(p.2 D)))

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r :=
  let f := F.getD l (1, 0)
  let X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart f.1 f.2
  { constants := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (N.constants : Set (FractionRing A)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F} ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1)
    chart := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X
    numGeneratorSets := N.numGeneratorSets + 1
    generatorSets := Fin.snoc (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X f.1 f.2 (N.generatorSets i))) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X {AddMonoidAlgebra.single f.2 f.1})
    piCoefficient := (N.piCoefficient * f.1) ^ 2 * N.weightTwoCoefficients D ^ (-((N.piExponent + f.2) D))
    piExponent := 2 • (N.piExponent + f.2) - ((N.piExponent + f.2) D) • (2 • Pi.single D 1)
    weightTwoCoefficients := N.weightTwoCoefficients
    divisorGenerators := fun D' => if D' = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D X (N.piCoefficient * f.1) (N.piExponent + f.2) else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X f.1 f.2 (N.divisorGenerators D')) }

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ListTreeParentIndexing : Prop :=
  ∀ (α : Type u) [Inhabited α] (L₀ : List α) (ch : ℕ → α → List α),
    let Lv : ℕ → List α := fun d => Nat.rec L₀ (fun d L => L.flatMap (ch d)) d
    ∃ par : ℕ → ℕ → ℕ × ℕ, ∀ d,
      (∀ i < (Lv (d + 1)).length, (par d i).1 < (Lv d).length ∧
        (par d i).2 < (ch d ((Lv d)[(par d i).1]!)).length ∧
        (Lv (d + 1))[i]! = (ch d ((Lv d)[(par d i).1]!))[(par d i).2]!) ∧
      (∀ j < (Lv d).length, ∀ l < (ch d ((Lv d)[j]!)).length, ∃ i < (Lv (d + 1)).length, par d i = (j, l))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence : Prop :=
  ∀ (A : Type u) [CommRing A] (gens gens' : ℕ → ℕ → List (FractionRing A)) (par par' : ℕ → ℕ → ℕ × ℕ) (t : ℕ),
    (∀ t' < t, gens' t' = gens t' ∧ par' t' = par t') → ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens' par' t i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupTransfer : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)]
    (r : ℕ) (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (X : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A), g ≠ 0 →
    (fun x => (AddMonoidAlgebra.single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) G g : Set _) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((fun x => (AddMonoidAlgebra.single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ''
        ((X : Set (FractionRing A)) ∪ (fun y => y * g⁻¹) '' G))))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsSquareList : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r), D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG →
    ∃ F : List (K × (Fin r → ℤ)), F ≠ [] ∧
      (∀ p ∈ F, p.1 ≠ 0 ∧ ∃ h : AddMonoidAlgebra.single p.2 p.1 ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) ∧
      (∀ x : R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R → ∃ a : Fin F.length → R,
        (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single (F.get i).2 (F.get i).1) ∧
      ∀ (c : K) (m : Fin r → ℤ), ∀ h : AddMonoidAlgebra.single m c ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R →
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun p => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ p.1 p.2) '' {p | p ∈ F})

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) : Prop :=
  ∀ C C' : Subalgebra A (FractionRing A), Dom C → Dom C' → ∀ h : C ≤ C',
    ∀ (m : ℕ) (Q : Ideal C') [Q.IsPrime], (CI C' m ≤ Q ↔ (CI C m).map (Subalgebra.inclusion h) ≤ Q)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.PowerOfPiInTraceIdeal : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r), D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG →
    ∃ (N : ℕ) (h : AddMonoidAlgebra.single nπ cπ ^ N ∈ R), (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList {K : Type u} [Field K] {k : Type u} [Field k] [Algebra k K] (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (τ : Fin r → K)
    (D : Fin r) (F : List (K × (Fin r → ℤ))) : Prop :=
  F ≠ [] ∧
  (∀ p ∈ F, p.1 ≠ 0 ∧ ∃ h : AddMonoidAlgebra.single p.2 p.1 ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) ∧
  (∀ x : R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R → ∃ a : Fin F.length → R,
    (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single (F.get i).2 (F.get i).1) ∧
  ∀ (c : K) (m : Fin r → ℤ), ∀ h : AddMonoidAlgebra.single m c ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun p => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ p.1 p.2) '' {p | p ∈ F})

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariantStep : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (Dset : Finset (Fin r))
    (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom →
    (∀ (C : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A), g ≠ 0 → g ∈ G →
      Dom C → Dom (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g)) →
    D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N →
    ∀ F, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F → ∀ l < F.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx (Dset.erase D) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeOverlapStep : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (Dset : Finset (Fin r))
    (N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r), D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N N' → ∀ F F', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N'.chart N'.weightTwoCoefficients D F' →
    Submodule.span (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F} =
        Submodule.span (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.weightTwoCoefficients F'} ∧
      ∀ l < F.length, ∀ l' < F'.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l')

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (Dset : Finset (Fin r))
    (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')] (P' : Ideal A') [P'.IsPrime]
    (_hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (φ₁ φ₂ : FractionRing A →+* FractionRing A')
    (_hφ₁ : ∀ c : k, φ₁ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (_hφ₂ : ∀ c : k, φ₂ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (a : A'), a ∉ P' →
    let B := Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
    ∀ (N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r), D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B N N' → ∀ F F', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N'.chart N'.weightTwoCoefficients D F' →
      _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set _)))
          (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F})).restrictScalars A')
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set _)))
          (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.weightTwoCoefficients F'})).restrictScalars A') ∧
      ∀ l < F.length, ∀ l' < F'.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l')

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsAdmissibleChainPrefix {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)]
    (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤)) (n : ℕ) (mc : ℕ → ℕ)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ) : Prop :=
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  let ι : A →ₐ[A] K := Algebra.ofId _ _
  let C := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par
  let Sj : Ideal A := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W
  let 𝔟 : Ideal A := Ideal.span {a | ι a ∈ gens 0 0}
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
    ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w → ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.variety.X, ⊤)),
      (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
      (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
      ∀ t < n, ∀ i < mc t, ∀ i' < mc t, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
        ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C t i : Set K)) ∪ φ₂ '' (C t i' : Set K)))
          (φ₁ '' {g | g ∈ gens t i})).restrictScalars Γ(Y.variety.X, ⊤))
        ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C t i : Set K)) ∪ φ₂ '' (C t i' : Set K)))
          (φ₂ '' {g | g ∈ gens t i'})).restrictScalars Γ(Y.variety.X, ⊤)))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart {A : Type u} [CommRing A] [IsDomain A] (𝔞 : Ideal A) (C : Subalgebra A (FractionRing A)) : Prop :=
  IsIntegrallyClosed C ∧ ∃ t ∈ C, t ≠ 0 ∧
    Submodule.span C (algebraMap A (FractionRing A) '' (𝔞 : Set A)) = Submodule.span C {t}

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistRootChartNodes (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤)),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartDataAt R W hW w 𝔞 (CI k s j R W) →
    ∃ (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
      (r : ℕ) (cidx : Fin r ↪ ℕ) (L₀ : ℕ → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k Γ(W.variety.X, ⊤) r),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsAdmissibleChainPrefix R W hW w 𝔞 n mc gens par ∧
      ∀ i < mc n, ∀ i' < mc n,
        (L₀ i).constants = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i ∧ (L₀ i).numGeneratorSets = (L₀ i').numGeneratorSets ∧
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal
          (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx Finset.univ (L₀ i) ∧
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (L₀ i) (L₀ i') ∧
        ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
          ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
          ∀ (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
            (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
            (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
            ∃ a : Γ(Y.variety.X, ⊤), a ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧
              _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
                {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹})
                (L₀ i) (L₀ i')

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsLeafColumnGenerators : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N →
    ∃ col : ℕ ⊕ ℕ → List (FractionRing A),
      let NC : Finset (ℕ ⊕ ℕ) := (Finset.univ.image (fun D : Fin r => Sum.inl (cidx D))) ∪
        ((Finset.range N.numGeneratorSets).image Sum.inr)
      let colId : ℕ ⊕ ℕ → Ideal N.constants := fun c => Ideal.span {x | (x : FractionRing A) ∈ col c}
      (∀ c ∈ NC, ∀ g ∈ col c, g ∈ N.constants) ∧
      (∀ D : Fin r, colId (Sum.inl (cidx D)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D))) ∧
      (∀ i : Fin N.numGeneratorSets, colId (Sum.inr i) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets i))) ∧
      (∀ (Q : Ideal N.constants) [Q.IsPrime], Q.comap (algebraMap A N.constants) ≤ pw →
        IsRegularLocalRing (Localization.AtPrime Q) ∧
        (∃ (d : ℕ) (y : Fin d → N.constants), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q y ∧
          ∃ σ : {c : NC // colId c.1 ≤ Q} → Fin d, Function.Injective σ ∧
            ∀ c, (colId c.1.1).map (algebraMap N.constants (Localization.AtPrime Q)) =
              Ideal.span {algebraMap N.constants (Localization.AtPrime Q) (y (σ c))}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          IW.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          Sj.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (IW.map (algebraMap A N.constants) ≤ Q → ∃ c ∈ NC, colId c ≤ Q)) ∧
      (∀ m : ℕ, Sum.inl m ∈ NC →
        (∀ (Q : Ideal N.constants) [Q.IsPrime], ¬ Sj.map (algebraMap A N.constants) ≤ Q → (colId (Sum.inl m) ≤ Q ↔ CI N.constants m ≤ Q)) ∧
        ∀ Q ∈ (colId (Sum.inl m)).minimalPrimes, ¬ Sj.map (algebraMap A N.constants) ≤ Q) ∧
      (∀ m : ℕ, Sum.inl m ∉ NC → ∀ (Q : Ideal N.constants) [Q.IsPrime], Q.comap (algebraMap A N.constants) ≤ pw → ¬ CI N.constants m ≤ Q) ∧
      (∀ (Q : Ideal N.constants) [Q.IsPrime], Q.comap (algebraMap A N.constants) ≤ pw →
        (Sj.map (algebraMap A N.constants) ≤ Q ↔ ∃ m, Sum.inr m ∈ NC ∧ colId (Sum.inr m) ≤ Q))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartTreeAssembly (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : Prop :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ListTreeParentIndexing.{u} → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence.{u} → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupTransfer.{u} → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsSquareList.{u} → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.PowerOfPiInTraceIdeal.{u} → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariantStep.{u} →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeOverlapStep.{u} → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderBaseChange.{u} → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistRootChartNodes CI → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsLeafColumnGenerators.{u} →
    (∀ (k : Type u) [Field k] [PerfectField k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine W.variety.X →
      ∀ [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 →
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞)) →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartDataGivesChainPresentation CI

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
