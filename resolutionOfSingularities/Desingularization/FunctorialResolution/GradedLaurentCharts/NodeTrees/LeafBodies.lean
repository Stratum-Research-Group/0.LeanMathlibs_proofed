import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ChainShape
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ColumnCanonicity
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LeafDivisorColumns
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeBaseChangeSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LeafBodies
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices (cidx : Fin r ↪ ℕ) (s : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (Finset.univ.image (fun D : Fin r => Sum.inl (cidx D))) ∪ ((Finset.range s).image Sum.inr)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C) (cidx : Fin r ↪ ℕ)
    (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (col : ℕ ⊕ ℕ → List (FractionRing A)) : Prop :=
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

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.SatisfiesLeafConditions (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (C : Subalgebra A (FractionRing A)) (col : ℕ ⊕ ℕ → List (FractionRing A)) (NC : Finset (ℕ ⊕ ℕ)) : Prop :=
      let colId : ℕ ⊕ ℕ → Ideal C := fun c => Ideal.span {x | (x : FractionRing A) ∈ col c}
      (∀ c ∈ NC, ∀ g ∈ col c, g ∈ C) ∧
      (∀ (Q : Ideal C) [Q.IsPrime], Q.comap (algebraMap A C) ≤ pw →
        IsRegularLocalRing (Localization.AtPrime Q) ∧
        (∃ (d : ℕ) (y : Fin d → C), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q y ∧
          ∃ σ : {c : NC // colId c.1 ≤ Q} → Fin d, Function.Injective σ ∧
            ∀ c, (colId c.1.1).map (algebraMap C (Localization.AtPrime Q)) =
              Ideal.span {algebraMap C (Localization.AtPrime Q) (y (σ c))}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          IW.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          Sj.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (IW.map (algebraMap A C) ≤ Q → ∃ c ∈ NC, colId c ≤ Q)) ∧
      (∀ m : ℕ, Sum.inl m ∈ NC →
        (∀ (Q : Ideal C) [Q.IsPrime], ¬ Sj.map (algebraMap A C) ≤ Q → (colId (Sum.inl m) ≤ Q ↔ CI C m ≤ Q)) ∧
        ∀ Q ∈ (colId (Sum.inl m)).minimalPrimes, ¬ Sj.map (algebraMap A C) ≤ Q) ∧
      (∀ m : ℕ, Sum.inl m ∉ NC → ∀ (Q : Ideal C) [Q.IsPrime], Q.comap (algebraMap A C) ≤ pw → ¬ CI C m ≤ Q) ∧
      (∀ (Q : Ideal C) [Q.IsPrime], Q.comap (algebraMap A C) ≤ pw →
        (Sj.map (algebraMap A C) ≤ Q ↔ ∃ m, Sum.inr m ∈ NC ∧ colId (Sum.inr m) ≤ Q))

section

variable {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C} {cidx : Fin r ↪ ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_isLeafColumnData (hLeaf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsLeafColumnGenerators.{u})
    (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A))) [pw.IsPrime]
    (Dom : Subalgebra A (FractionRing A) → Prop) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N) :
    ∃ col, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N col :=
  hLeaf k A r hkA Sj IW pw CI Dom cidx N h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.satisfiesLeafConditions_of_isLeafColumnData {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {col : ℕ ⊕ ℕ → List (FractionRing A)} (hb : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N col) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.SatisfiesLeafConditions Sj IW pw CI N.constants col (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx N.numGeneratorSets) :=
  ⟨hb.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.satisfiesLeafConditions_congr {C C' : Subalgebra A (FractionRing A)} {col : ℕ ⊕ ℕ → List (FractionRing A)} {NC NC' : Finset (ℕ ⊕ ℕ)}
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.SatisfiesLeafConditions Sj IW pw CI C col NC) (hC : C = C') (hNC : NC = NC') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.SatisfiesLeafConditions Sj IW pw CI C' col NC' := by
  subst hC
  subst hNC
  exact h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {col : ℕ ⊕ ℕ → List (FractionRing A)} (hb : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N col) :
    ∀ c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx N.numGeneratorSets, ∀ g ∈ col c, g ∈ N.constants := hb.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_divisor_eq {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {col : ℕ ⊕ ℕ → List (FractionRing A)} (hb : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N col)
    (D : Fin r) :
    Ideal.span {x : N.constants | (x : FractionRing A) ∈ col (Sum.inl (cidx D))} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D)) :=
  hb.2.1 D

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_exceptional_eq {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {col : ℕ ⊕ ℕ → List (FractionRing A)} (hb : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N col)
    (i : ℕ) (hi : i < N.numGeneratorSets) :
    Ideal.span {x : N.constants | (x : FractionRing A) ∈ col (Sum.inr i)} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets ⟨i, hi⟩)) :=
  hb.2.2.1 ⟨i, hi⟩

end

section

variable {N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.overlap_degreeZeroPart_eq (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N N') :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants) : Set _) :=
  h.2.2.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeOverlap_length_eq (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N N') : N.numGeneratorSets = N'.numGeneratorSets := h.2.2.2.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.overlap_idealOfSet_exceptional_eq (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N N') (i : ℕ) (hi : i < N.numGeneratorSets) (hi' : i < N'.numGeneratorSets) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (N.generatorSets ⟨i, hi⟩) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (N'.generatorSets ⟨i, hi'⟩) :=
  h.2.2.2.2.1 i hi hi'

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.overlap_idealOfSet_divisor_eq (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N N') (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (N.divisorGenerators D) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (N'.divisorGenerators D) :=
  h.2.2.2.2.2.1 D

variable {K' : Type u} [Field K'] [Algebra k K'] {φ₁ φ₂ : FractionRing A →+* K'} {B : Set K'}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_degreeZeroPart_eq (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B N N') :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) =
      (fun x => AddMonoidAlgebra.single 0 x) ''
        (Algebra.adjoin k ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set (FractionRing A)) ∪ B) : Set K') :=
  h.2.2.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_length_eq (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B N N') : N.numGeneratorSets = N'.numGeneratorSets := h.2.2.2.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_idealOfSet_exceptional_eq (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B N N') (i : ℕ) (hi : i < N.numGeneratorSets) (hi' : i < N'.numGeneratorSets) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₁ '' N.generatorSets ⟨i, hi⟩) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₂ '' N'.generatorSets ⟨i, hi'⟩) := by
  have hz := h.2.2.2.2.1 i hi hi'
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.image_laurentMap_eq, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.image_laurentMap_eq] at hz
  exact hz

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_idealOfSet_divisor_eq (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B N N') (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₁ '' N.divisorGenerators D) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₂ '' N'.divisorGenerators D) := by
  have hd := h.2.2.2.2.2.1 D
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.image_laurentMap_eq, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.image_laurentMap_eq] at hd
  exact hd

end

section

variable {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
  {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}
  {col col' : ℕ ⊕ ℕ → List (FractionRing A)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.leafColumns_overlap (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N) (hN' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N')
    (hov : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N N') (hb : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N col) (hb' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N' col')
    (c : ℕ ⊕ ℕ) (hc : c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx N.numGeneratorSets) :
    Submodule.span (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants)) {g | g ∈ col c} =
      Submodule.span (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants)) {g | g ∈ col' c} := by
  have hc' : c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx N'.numGeneratorSets := by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeOverlap_length_eq hov]; exact hc
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isLeafNode_of_nodeInvariant_empty hN
  have h' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isLeafNode_of_nodeInvariant_empty hN'
  rcases Finset.mem_union.mp hc with hc1 | hc1
  · obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hc1
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_overlap N N' h h' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.overlap_degreeZeroPart_eq hov) (N.divisorGenerators D) (N'.divisorGenerators D) (h.2.2.2.2 D) (h'.2.2.2.2 D) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.overlap_idealOfSet_divisor_eq hov D) _ _
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart hb _ hc) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart hb' _ hc') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_divisor_eq hb D) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_divisor_eq hb' D)
  · obtain ⟨m, hm0, rfl⟩ := Finset.mem_image.mp hc1
    have hm1 : m < N.numGeneratorSets := Finset.mem_range.mp hm0
    have hm2 : m < N'.numGeneratorSets := by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeOverlap_length_eq hov]; exact hm1
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_overlap N N' h h' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.overlap_degreeZeroPart_eq hov) (N.generatorSets ⟨m, hm1⟩) (N'.generatorSets ⟨m, hm2⟩) (h.2.2.2.1 _) (h'.2.2.2.1 _)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.overlap_idealOfSet_exceptional_eq hov m hm1 hm2) _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart hb _ hc) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart hb' _ hc') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_exceptional_eq hb m hm1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_exceptional_eq hb' m hm2)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.leafColumns_canonical {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (P' : Ideal A') [P'.IsPrime] (a : A') (ha : a ∉ P') (φ₁ φ₂ : FractionRing A →+* FractionRing A')
    (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N) (hN' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N')
    (hcn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) N N')
    (hb : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N col) (hb' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N' col')
    (c : ℕ ⊕ ℕ) (hc : c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx N.numGeneratorSets) :
    _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set (FractionRing A))))
        (φ₁ '' {g | g ∈ col c})).restrictScalars A')
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set (FractionRing A))))
        (φ₂ '' {g | g ∈ col' c})).restrictScalars A') := by
  have hc' : c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx N'.numGeneratorSets := by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_length_eq hcn]; exact hc
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isLeafNode_of_nodeInvariant_empty hN
  have h' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isLeafNode_of_nodeInvariant_empty hN'
  rcases Finset.mem_union.mp hc with hc1 | hc1
  · obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hc1
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_canonical hkA' P' a ha φ₁ φ₂ N N' h h' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_degreeZeroPart_eq hcn) (N.divisorGenerators D) (N'.divisorGenerators D) (h.2.2.2.2 D) (h'.2.2.2.2 D)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_idealOfSet_divisor_eq hcn D) _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart hb _ hc) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart hb' _ hc') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_divisor_eq hb D) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_divisor_eq hb' D)
  · obtain ⟨m, hm0, rfl⟩ := Finset.mem_image.mp hc1
    have hm1 : m < N.numGeneratorSets := Finset.mem_range.mp hm0
    have hm2 : m < N'.numGeneratorSets := by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_length_eq hcn]; exact hm1
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_canonical hkA' P' a ha φ₁ φ₂ N N' h h' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_degreeZeroPart_eq hcn) (N.generatorSets ⟨m, hm1⟩) (N'.generatorSets ⟨m, hm2⟩) (h.2.2.2.1 _)
      (h'.2.2.2.1 _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.canonical_idealOfSet_exceptional_eq hcn m hm1 hm2) _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart hb _ hc) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.column_mem_chart hb' _ hc') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_exceptional_eq hb m hm1)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIdeal_exceptional_eq hb' m hm2)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LeafBodies
