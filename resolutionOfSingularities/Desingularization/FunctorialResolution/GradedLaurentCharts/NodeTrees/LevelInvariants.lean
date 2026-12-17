import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeLevels
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LevelInvariants
universe u

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

section

variable (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
  (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeInvariant_iteratedInversionInvariant {Dset : Finset (Fin r)} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators := h.2.2.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList (hSq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsSquareList.{u}) (d : ℕ) (h : d < r) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
    (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients ⟨d, h⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d N) :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_spec d h N (hSq k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) N.divisorGenerators ⟨d, h⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_levelDirections d h)
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeInvariant_iteratedInversionInvariant Sj IW pw CI Dom cidx hN))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_parent_of_lt_length_treeLevel_succ {L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)} {par : ℕ → ℕ → ℕ × ℕ} (hpar : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsParentIndexing L₀ par) (d i : ℕ)
    (hi : i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ (d + 1)).length) :
    ∃ hd : d < r, (par d i).1 < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length ∧ (par d i).2 < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[(par d i).1]!).length ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ (d + 1))[i]! = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[(par d i).1]! ⟨d, hd⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[(par d i).1]!) (par d i).2 := by
  have hp := hpar d i hi
  have hd : d < r := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.lt_of_lt_length_children d _ _ hp.2.1
  have hl : (par d i).2 < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[(par d i).1]!)).length := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.length_children d hd]
    exact hp.2.1
  refine ⟨hd, hp.1, hl, ?_⟩
  rw [hp.2.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children_getElem d hd _ _ hl]

variable (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) (par : ℕ → ℕ → ℕ × ℕ)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeInvariant_treeLevel (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (hSq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsSquareList.{u}) (hStep : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariantStep.{u}) (hmono : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom)
    (hdom : ∀ (C : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A), g ≠ 0 → g ∈ G →
      Dom C → Dom (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g))
    (hpar : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsParentIndexing L₀ par) (h0 : ∀ i < L₀.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Finset.univ L₀[i]!) :
    ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]! := by
  intro d
  induction d with
  | zero =>
    intro i hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections_zero]
    exact h0 i hi
  | succ d ih =>
    intro i hi
    obtain ⟨hd, hc'⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_parent_of_lt_length_treeLevel_succ hpar d i hi
    rw [hc'.2.2, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections_erase d hd]
    exact hStep k A r hkA Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) _ ⟨d, hd⟩ hmono hdom (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_levelDirections d hd) (ih _ hc'.1) _
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (ih _ hc'.1)) _ hc'.2.1

variable (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
  (hSq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsSquareList.{u})
  (hinv : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!)

include hkA hSq hinv in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeOverlap_treeLevel (hOv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeOverlapStep.{u}) (hpar : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsParentIndexing L₀ par)
    (h0 : ∀ i < L₀.length, ∀ i' < L₀.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap L₀[i]! L₀[i']!) :
    ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length, ∀ i' < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]! (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']! := by
  intro d
  induction d with
  | zero => exact h0
  | succ d ih =>
    intro i hi i' hi'
    obtain ⟨hd, hc'⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_parent_of_lt_length_treeLevel_succ hpar d i hi
    obtain ⟨_, hc2'⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_parent_of_lt_length_treeLevel_succ hpar d i' hi'
    rw [hc'.2.2, hc2'.2.2]
    exact (hOv k A r hkA Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) _ _ ⟨d, hd⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_levelDirections d hd) (hinv d _ hc'.1)
      (hinv d _ hc2'.1) (ih _ hc'.1 _ hc2'.1) _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d _ hc'.1))
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d _ hc2'.1))).2 _ hc'.2.1 _ hc2'.2.1

include hkA hSq hinv in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_squaredNorms_eq_of_overlap (hOv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeOverlapStep.{u})
    (hov : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length, ∀ i' < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]! (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!)
    (d : ℕ) (hd : d < r) (i : ℕ) (hi : i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length) (i' : ℕ) (hi' : i' < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length) :
    Submodule.span (Algebra.adjoin A (((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!.constants : Set (FractionRing A)) ∪ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!.constants))
        {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!)} =
      Submodule.span (Algebra.adjoin A (((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!.constants : Set (FractionRing A)) ∪ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!.constants))
        {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!)} :=
  (hOv k A r hkA Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) _ _ ⟨d, hd⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_levelDirections d hd) (hinv d _ hi)
      (hinv d _ hi') (hov d _ hi _ hi') _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d _ hi))
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d _ hi'))).1

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsCanonicalList (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')] (P' : Ideal A')
    (φ₁ φ₂ : FractionRing A →+* FractionRing A') (L : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) : Prop :=
  ∀ i < L.length, ∀ i' < L.length, ∃ a : A', a ∉ P' ∧
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) L[i]! L[i']!

variable (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')] (P' : Ideal A') [P'.IsPrime]
  (φ₁ φ₂ : FractionRing A →+* FractionRing A')
  (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
  (hφ₁ : ∀ c : k, φ₁ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
  (hφ₂ : ∀ c : k, φ₂ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)

include hkA hSq hinv hkA' hφ₁ hφ₂ in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isCanonicalList_treeLevel (hCan : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderBaseChange.{u}) (hpar : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsParentIndexing L₀ par) (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsCanonicalList A' P' φ₁ φ₂ L₀) :
    ∀ d, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsCanonicalList A' P' φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d) := by
  intro d
  induction d with
  | zero => exact h0
  | succ d ih =>
    intro i hi i' hi'
    obtain ⟨hd, hc'⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_parent_of_lt_length_treeLevel_succ hpar d i hi
    obtain ⟨_, hc2'⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_parent_of_lt_length_treeLevel_succ hpar d i' hi'
    obtain ⟨a, ha⟩ := ih _ hc'.1 _ hc2'.1
    refine ⟨a, ha.1, ?_⟩
    rw [hc'.2.2, hc2'.2.2]
    exact (hCan k A r hkA Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) A' P' hkA' φ₁ φ₂ hφ₁ hφ₂ a ha.1 _ _ ⟨d, hd⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_levelDirections d hd)
      (hinv d _ hc'.1) (hinv d _ hc2'.1) ha.2 _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d _ hc'.1))
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d _ hc2'.1))).2 _ hc'.2.1 _ hc2'.2.1

include hkA hSq hinv hkA' hφ₁ hφ₂ in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.agreeNear_span_squaredNorms (hCan : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderBaseChange.{u}) (d : ℕ) (hd : d < r) (hcan : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsCanonicalList A' P' φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d))
    (i : ℕ) (hi : i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length) (i' : ℕ) (hi' : i' < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length) :
    _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!.constants : Set (FractionRing A))) ∪
          φ₂ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!.constants : Set (FractionRing A))))
        (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!)})).restrictScalars A')
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!.constants : Set (FractionRing A))) ∪
          φ₂ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!.constants : Set (FractionRing A))))
        (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i']!)})).restrictScalars A') := by
  obtain ⟨a, ha⟩ := hcan _ hi _ hi'
  exact (hCan k A r hkA Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) A' P' hkA' φ₁ φ₂ hφ₁ hφ₂ a ha.1 _ _ ⟨d, hd⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_levelDirections d hd)
      (hinv d _ hi) (hinv d _ hi') ha.2 _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d _ hi))
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d _ hi'))).1

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LevelInvariants
