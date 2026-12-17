import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeLevels
universe u

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections (r d : ℕ) : Finset (Fin r) := Finset.univ.filter (fun D : Fin r => d ≤ D.val)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_levelDirections (d : ℕ) (h : d < r) : (⟨d, h⟩ : Fin r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections_erase (d : ℕ) (h : d < r) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r d).erase ⟨d, h⟩ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r (d + 1) := by
  ext D
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · intro h12
    have : D.val ≠ d := fun e => h12.1 (Fin.ext e)
    omega
  · intro h2
    refine ⟨fun e => ?_, by omega⟩
    rw [e] at h2
    simp at h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections_zero : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r 0 = Finset.univ := by
  ext D
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections_self : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections r r = ∅ := by
  ext D
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
  exact D.2

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList (d : ℕ) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) : List (FractionRing A × (Fin r → ℤ)) :=
  if h : d < r then
    (if hF : ∃ F, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients (⟨d, h⟩ : Fin r) F then Classical.choose hF else [])
  else []

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children (d : ℕ) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) :=
  if h : d < r then (List.range (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d N).length).map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N ⟨d, h⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d N)) else []

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) (d : ℕ) : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) :=
  Nat.rec (motive := fun _ => List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) L₀ (fun d L => L.flatMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d)) d

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel_zero (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ 0 = L₀ := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel_succ (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) (d : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ (d + 1) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).flatMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d) := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList_spec (d : ℕ) (h : d < r) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hF : ∃ F, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients (⟨d, h⟩ : Fin r) F) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients (⟨d, h⟩ : Fin r) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d N) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList
  rw [dif_pos h, dif_pos hF]
  exact Classical.choose_spec hF

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.length_children (d : ℕ) (h : d < r) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d N).length = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d N).length := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children
  rw [dif_pos h, List.length_map, List.length_range]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children_of_le (d : ℕ) (h : ¬ d < r) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d N = [] := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children
  rw [dif_neg h]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children_getElem (d : ℕ) (h : d < r) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (l : ℕ) (hl : l < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d N).length) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d N)[l]! = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N ⟨d, h⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d N) l := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children
  rw [dif_pos h]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some,
    Option.getD_some]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.lt_of_lt_length_children (d : ℕ) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (l : ℕ) (hl : l < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d N).length) : d < r := by
  by_contra h
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children_of_le d h N] at hl
  simp at hl

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators (n : ℕ) (gP : ℕ → ℕ → List (FractionRing A)) (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) :
    ℕ → ℕ → List (FractionRing A) := fun t i =>
  if t < n then gP t i else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ (t - n))[i]!).weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList (t - n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ (t - n))[i]!)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent (n : ℕ) (parP par : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ := fun t i =>
  if t < n then parP t i else par (t - n) i

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount (n : ℕ) (mcP : ℕ → ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) : ℕ → ℕ := fun t =>
  if t < n then mcP t else (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ (t - n)).length

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt {n : ℕ} (gP : ℕ → ℕ → List (FractionRing A)) (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) {t : ℕ} (ht : t < n)
    (i : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gP L₀ t i = gP t i := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators
  rw [if_pos ht]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add (n : ℕ) (gP : ℕ → ℕ → List (FractionRing A)) (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) (d i : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gP L₀ (n + d) i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!).weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_of_lt {n : ℕ} (parP par : ℕ → ℕ → ℕ × ℕ) {t : ℕ} (ht : t < n) (i : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par t i = parP t i := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent
  rw [if_pos ht]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_add (n : ℕ) (parP par : ℕ → ℕ → ℕ × ℕ) (d i : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par (n + d) i = par d i := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt {n : ℕ} (mcP : ℕ → ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) {t : ℕ} (ht : t < n) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mcP L₀ t = mcP t := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount
  rw [if_pos ht]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add (n : ℕ) (mcP : ℕ → ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) (d : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mcP L₀ (n + d) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainChart_succ (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ) (t i : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par (t + 1) i =
      _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t (par t i).1 : Set (FractionRing A)) {g | g ∈ gens t (par t i).1}
        ((gens t (par t i).1).getD (par t i).2 1) := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainChart_assembled_of_le (hP0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence.{u}) (n : ℕ) (gP : ℕ → ℕ → List (FractionRing A))
    (parP par : ℕ → ℕ → ℕ × ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) (t : ℕ) (ht : t ≤ n) (i : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gP L₀) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par) t i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gP parP t i :=
  hP0 A gP (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gP L₀) parP (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par) t
    (fun t' ht' => ⟨funext fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt gP L₀ (by omega) i, funext fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_of_lt parP par (by omega) i⟩) i

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsParentIndexing (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) (par : ℕ → ℕ → ℕ × ℕ) : Prop :=
  ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ (d + 1)).length, (par d i).1 < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length ∧
    (par d i).2 < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[(par d i).1]!)).length ∧
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ (d + 1))[i]! = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[(par d i).1]!))[(par d i).2]!

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainChart_assembled_treeLevel (hP0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence.{u}) (n : ℕ) (gP : ℕ → ℕ → List (FractionRing A))
    (parP par : ℕ → ℕ → ℕ × ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)) (hpar : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsParentIndexing L₀ par)
    (hC0 : ∀ i < L₀.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gP parP n i = (L₀[i]!).constants) :
    ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gP L₀) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par) (n + d) i = ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[i]!).constants := by
  intro d
  induction d with
  | zero =>
    intro i hi
    show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gP L₀) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par) n i = (L₀[i]!).constants
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainChart_assembled_of_le hP0 n gP parP par L₀ n le_rfl i]
    exact hC0 i hi
  | succ d ih =>
    intro i hi
    have hp := hpar d i hi
    have hd : d < r := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.lt_of_lt_length_children d _ _ hp.2.1
    have hl : (par d i).2 < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.traceSquareList d ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L₀ d)[(par d i).1]!)).length := by
      rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.length_children d hd]
      exact hp.2.1
    rw [show n + (d + 1) = (n + d) + 1 from rfl, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainChart_succ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_add, ih _ hp.1, hp.2.2,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children_getElem d hd _ _ hl]
    rfl

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeLevels
