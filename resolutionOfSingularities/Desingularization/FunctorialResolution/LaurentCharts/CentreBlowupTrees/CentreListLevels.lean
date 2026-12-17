import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeLevels
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListLevels
universe u

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b : ℕ) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) : List (FractionRing A × (Fin r → ℤ)) :=
  if hF : ∃ L, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L then Classical.choose hF else []

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children (b₀ d : ℕ) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) :=
  if d + 1 < b₀ then (List.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) N).length).map (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) N)) else []

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level (b₀ : ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) (d : ℕ) : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) :=
  Nat.rec (motive := fun _ => List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) L₀ (fun d L => L.flatMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d)) d

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_zero (b₀ : ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ 0 = L₀ := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ (b₀ : ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) (d : ℕ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ (d + 1) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).flatMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d) := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_spec (b : ℕ) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) (hF : ∃ L, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList b N) := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList
  rw [dif_pos hF]
  exact Classical.choose_spec hF

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.length_children (b₀ d : ℕ) (h : d + 1 < b₀) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) : (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d N).length = (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) N).length := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children
  rw [if_pos h, List.length_map, List.length_range]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children_eq_nil (b₀ d : ℕ) (h : ¬ d + 1 < b₀) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d N = [] := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children
  rw [if_neg h]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children_get (b₀ d : ℕ) (h : d + 1 < b₀) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) (l : ℕ) (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) N).length) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d N)[l]! = _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) N) l := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children
  rw [if_pos h]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some,
    Option.getD_some]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.lt_of_lt_length_children (b₀ d : ℕ) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) (l : ℕ) (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d N).length) : d + 1 < b₀ := by
  by_contra h
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children_eq_nil b₀ d h N] at hl
  simp at hl

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators (n b₀ : ℕ) (gP : ℕ → ℕ → List (FractionRing A)) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) :
    ℕ → ℕ → List (FractionRing A) := fun t i =>
  if t < n then gP t i else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ (t - n))[i]!).coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - (t - n)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ (t - n))[i]!)

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount (n b₀ : ℕ) (mcP : ℕ → ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) : ℕ → ℕ := fun t =>
  if t < n then mcP t else (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ (t - n)).length

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt {n b₀ : ℕ} (gP : ℕ → ℕ → List (FractionRing A)) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) {t : ℕ} (ht : t < n)
    (i : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gP L₀ t i = gP t i := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators; rw [if_pos ht]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add (n b₀ : ℕ) (gP : ℕ → ℕ → List (FractionRing A)) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) (d i : ℕ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gP L₀ (n + d) i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!).coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!) := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt {n b₀ : ℕ} (mcP : ℕ → ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) {t : ℕ} (ht : t < n) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mcP L₀ t = mcP t := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount; rw [if_pos ht]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add (n b₀ : ℕ) (mcP : ℕ → ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) (d : ℕ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mcP L₀ (n + d) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.chainChart_prefix (hP0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence.{u}) (n b₀ : ℕ) (gP : ℕ → ℕ → List (FractionRing A))
    (parP par : ℕ → ℕ → ℕ × ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) (t : ℕ) (ht : t ≤ n) (i : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gP L₀) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par) t i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gP parP t i :=
  hP0 A gP (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gP L₀) parP (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par) t
    (fun t' ht' => ⟨funext fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt gP L₀ (by omega) i, funext fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_of_lt parP par (by omega) i⟩) i

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap (b₀ : ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) (par : ℕ → ℕ → ℕ × ℕ) : Prop :=
  ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ (d + 1)).length, (par d i).1 < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length ∧
    (par d i).2 < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[(par d i).1]!)).length ∧
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ (d + 1))[i]! = (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[(par d i).1]!))[(par d i).2]!

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ_eq_child {b₀ : ℕ} {L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)} {par : ℕ → ℕ → ℕ × ℕ} (hpar : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap b₀ L₀ par) (d i : ℕ)
    (hi : i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ (d + 1)).length) :
    ∃ hd : d + 1 < b₀, (par d i).1 < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length ∧
      (par d i).2 < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[(par d i).1]!).length ∧
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ (d + 1))[i]! =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[(par d i).1]! (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[(par d i).1]!) (par d i).2 := by
  have hp := hpar d i hi
  have hd : d + 1 < b₀ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.lt_of_lt_length_children b₀ d _ _ hp.2.1
  have hl : (par d i).2 < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[(par d i).1]!)).length := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.length_children b₀ d hd]; exact hp.2.1
  exact ⟨hd, hp.1, hl, by rw [hp.2.2, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children_get b₀ d hd _ _ hl]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.chainChart_level (hP0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence.{u}) (n b₀ : ℕ) (gP : ℕ → ℕ → List (FractionRing A))
    (parP par : ℕ → ℕ → ℕ × ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) (hpar : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap b₀ L₀ par)
    (hC0 : ∀ i < L₀.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gP parP n i = (L₀[i]!).baseSubalgebra) :
    ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gP L₀) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par) (n + d) i = ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!).baseSubalgebra := by
  intro d
  induction d with
  | zero =>
    intro i hi
    show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gP L₀) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n parP par) n i = (L₀[i]!).baseSubalgebra
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.chainChart_prefix hP0 n b₀ gP parP par L₀ n le_rfl i]
    exact hC0 i hi
  | succ d ih =>
    intro i hi
    have hc := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ_eq_child hpar d i hi
    refine hc.elim fun hd hc' => ?_
    rw [show n + (d + 1) = (n + d) + 1 from rfl, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainChart_succ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_add, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add, ih _ hc'.1, hc'.2.2]
    rfl

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListLevels
