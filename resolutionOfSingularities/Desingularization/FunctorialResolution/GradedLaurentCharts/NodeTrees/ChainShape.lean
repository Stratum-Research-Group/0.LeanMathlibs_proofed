import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ColumnCanonicity
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LevelInvariants
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeLevels
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ChainShape
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_uniform_bound_range (P : ℕ → ℕ → Prop) (hmono : ∀ x m m', m ≤ m' → P x m → P x m') :
    ∀ M : ℕ, (∀ i < M, ∃ e, P i e) → ∃ E, ∀ i < M, P i E
  | 0, _ => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | M + 1, h => by
    refine (exists_uniform_bound_range P hmono M (fun i hi => h i (by omega))).elim fun E hE => ?_
    refine (h M (by omega)).elim fun e he => ⟨E + e, fun i hi => ?_⟩
    by_cases hiM : i < M
    · exact hmono _ _ _ (Nat.le_add_right _ _) (hE i hiM)
    · rw [show i = M by omega]; exact hmono _ _ _ (Nat.le_add_left _ _) he

section

variable (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A)) (par parT : ℕ → ℕ → ℕ × ℕ)
  (L0 : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_le (hlen : L0.length = mc n) (t : ℕ) (ht : t ≤ n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t = mc t := by
  by_cases h : t < n
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt mc L0 h
  · have e : t = n + 0 := by omega
    rw [e, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add]; exact hlen

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt (t : ℕ) (ht : ¬ t < n) : ∃ d, t = n + d := ⟨t - n, by omega⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_lt (hlen : L0.length = mc n)
    (hpre : ∀ t < n, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length)
    (hT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsParentIndexing L0 parT) :
    ∀ t < n + r, ∀ i < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 (t + 1), (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT t i).1 < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT t i).2 < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT t i).1).length := by
  intro t _ i hi
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_le n mc L0 hlen (t + 1) (by omega)] at hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_of_lt _ _ htn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt _ _ htn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt _ _ htn]; exact hpre t htn i hi
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    rw [show n + d + 1 = n + (d + 1) by omega, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi
    have hp := hT d i hi
    have hd := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.lt_of_lt_length_children d _ _ hp.2.1
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add]
    refine ⟨hp.1, ?_⟩
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList, List.length_map]
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.length_children d hd]; exact hp.2.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_surjective (hlen : L0.length = mc n)
    (hpre : ∀ t < n, ∀ i < mc t, ∀ l < (gens t i).length, ∃ i' < mc (t + 1), par t i' = (i, l))
    (hsurj : ∀ d, ∀ j < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d).length, ∀ l < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[j]!).length,
      ∃ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 (d + 1)).length, parT d i = (j, l)) :
    ∀ t < n + r, ∀ i < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t, ∀ l < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t i).length,
      ∃ i' < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 (t + 1), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT t i' = (i, l) := by
  intro t ht i hi l hl
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt _ _ htn] at hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt _ _ htn] at hl
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_le n mc L0 hlen (t + 1) (by omega)]
    refine (hpre t htn i hi l hl).elim fun i' hi' => ⟨i', hi'.1, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_of_lt _ _ htn]; exact hi'.2
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d < r := by omega
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add] at hl
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList, List.length_map] at hl
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.length_children d hd] at hl
    rw [show n + d + 1 = n + (d + 1) by omega, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add]
    refine (hsurj d i hi l hl).elim fun i' hi' => ⟨i', hi'.1, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_add]; exact hi'.2

variable (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
  (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ)
  (hSq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsSquareList.{u})
  (hinv : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!)
  (hchart : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d).length,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) (n + d) i = ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!).constants)
  (hpfx : ∀ t ≤ n, ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i)

include hSq hinv hchart hpfx in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_ne_nil_and_mem
    (hpre : ∀ t < n, ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i ∧
      g ∈ nonZeroDivisors (FractionRing A)) :
    ∀ t < n + r, ∀ i < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t i ≠ [] ∧ ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t i,
      g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i ∧ g ∈ nonZeroDivisors (FractionRing A) := by
  intro t ht i hi
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt _ _ htn] at hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt _ _ htn, hpfx t (le_of_lt htn) i]; exact hpre t htn i hi
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d < r := by omega
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add, hchart d i hi]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.squaredNorms_ne_nil_and_mem (hinv d i hi) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d i hi))

include hSq hinv hchart hpfx in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mem_span_assembledGenerators (hCo : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.PowerOfPiInTraceIdeal.{u})
    (hpre : ∃ e : ℕ, ∀ t < n, 0 < t → ∀ i < mc t, ∀ a ∈ Sj ^ e,
      algebraMap A (FractionRing A) a ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i) {g | g ∈ gens t i}) :
    ∃ e : ℕ, ∀ t < n + r, 0 < t → ∀ i < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t, ∀ a ∈ Sj ^ e,
      algebraMap A (FractionRing A) a ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t i} := by
  have hmono : ∀ (X : Submodule A (FractionRing A)) (e e' : ℕ), e ≤ e' →
      (∀ a ∈ Sj ^ e, algebraMap A (FractionRing A) a ∈ X) → ∀ a ∈ Sj ^ e', algebraMap A (FractionRing A) a ∈ X :=
    fun X e e' he h a ha => h a (Ideal.pow_le_pow_right he ha)
  have hnode : ∀ d < r, ∃ e, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d).length, ∀ a ∈ Sj ^ e, algebraMap A (FractionRing A) a ∈
      Submodule.span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.constants) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!)} := by
    intro d hd
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_uniform_bound_range (fun i e => ∀ a ∈ Sj ^ e, algebraMap A (FractionRing A) a ∈
      Submodule.span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.constants) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!)})
      (fun i e e' he h => hmono ((Submodule.span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.constants)
        {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!)}).restrictScalars A) e e' he h) _ ?_
    intro i hi
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mem_span_squaredNorms hCo (hinv d i hi) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_levelDirections d hd) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_isSquareList Sj IW pw CI Dom cidx hSq d hd _ (hinv d i hi))
  have hall := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_uniform_bound_range (fun d e => d < r → ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d).length, ∀ a ∈ Sj ^ e,
      algebraMap A (FractionRing A) a ∈
        Submodule.span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.constants) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!)})
    (fun d e e' he h hd i hi => hmono ((Submodule.span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.constants)
        {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!.weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]!)}).restrictScalars A) e e' he (h hd i hi)) r
    (fun d hd => (hnode d hd).elim fun e he => ⟨e, fun _ => he⟩)
  refine hpre.elim fun e₀ he₀ => hall.elim fun E hE => ⟨e₀ + E, fun t ht ht0 i hi a ha => ?_⟩
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt _ _ htn] at hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt _ _ htn, hpfx t (le_of_lt htn) i]
    exact he₀ t htn ht0 i hi a (Ideal.pow_le_pow_right (Nat.le_add_right _ _) ha)
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d < r := by omega
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add, hchart d i hi]
    exact hE d hd hd i hi a (Ideal.pow_le_pow_right (Nat.le_add_left _ _) ha)

variable (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))

include hSq hinv hchart hpfx hkA in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembled_overlap (hOv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeOverlapStep.{u})
    (hov : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d).length, ∀ i' < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i]! (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[i']!)
    (hpre : ∀ t < n, ∀ i < mc t, ∀ i' < mc t,
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i : Set (FractionRing A)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i'))
          {g | g ∈ gens t i} =
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i : Set (FractionRing A)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i'))
          {g | g ∈ gens t i'}) :
    ∀ t < n + r, ∀ i < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t, ∀ i' < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t,
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i : Set (FractionRing A)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i')) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t i} =
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i : Set (FractionRing A)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i')) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t i'} := by
  intro t ht i hi i' hi'
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt _ _ htn] at hi hi'
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt _ _ htn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt _ _ htn, hpfx t (le_of_lt htn) i, hpfx t (le_of_lt htn) i']
    exact hpre t htn i hi i' hi'
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d < r := by omega
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi hi'
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add, hchart d i hi, hchart d i' hi']
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_squaredNorms_eq_of_overlap Sj IW pw CI Dom cidx L0 hkA hSq hinv hOv hov d hd i hi i' hi'

include hSq hinv hchart hpfx hkA in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembled_canonical (hCan : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderBaseChange.{u}) (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (P' : Ideal A') [P'.IsPrime] (φ₁ φ₂ : FractionRing A →+* FractionRing A')
    (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (hφ₁ : ∀ c : k, φ₁ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (hφ₂ : ∀ c : k, φ₂ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (hcan : ∀ d, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsCanonicalList A' P' φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d))
    (hpre : ∀ t < n, ∀ i < mc t, ∀ i' < mc t, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i : Set (FractionRing A))) ∪
          φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i' : Set (FractionRing A))))
          (φ₁ '' {g | g ∈ gens t i})).restrictScalars A')
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i : Set (FractionRing A))) ∪
          φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i' : Set (FractionRing A))))
          (φ₂ '' {g | g ∈ gens t i'})).restrictScalars A')) :
    ∀ t < n + r, ∀ i < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t, ∀ i' < _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0 t, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i :
            Set (FractionRing A))) ∪ φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i' : Set (FractionRing A))))
          (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t i})).restrictScalars A')
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i :
            Set (FractionRing A))) ∪ φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i' : Set (FractionRing A))))
          (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0 t i'})).restrictScalars A') := by
  intro t ht i hi i' hi'
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt _ _ htn] at hi hi'
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt _ _ htn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt _ _ htn, hpfx t (le_of_lt htn) i, hpfx t (le_of_lt htn) i']
    exact hpre t htn i hi i' hi'
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d < r := by omega
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi hi'
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add, hchart d i hi, hchart d i' hi']
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.agreeNear_span_squaredNorms Sj IW pw CI Dom cidx L0 hkA hSq hinv A' P' φ₁ φ₂ hkA' hφ₁ hφ₂ hCan d hd (hcan d) i hi i' hi'

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ChainShape
