import Mathlib
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ParentIndices
section

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs (m : ℕ) (len : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range (len i)).map fun l => (i, l)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_indexPairs {m : ℕ} {len : ℕ → ℕ} {i l : ℕ} : (i, l) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs m len ↔ i < m ∧ l < len i := by
  simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount {α : Type*} (gens : ℕ → ℕ → List α) : ℕ → ℕ
  | 0 => 1
  | t + 1 => (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs (chainCount gens t) fun i => (gens t i).length).length

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent {α : Type*} (gens : ℕ → ℕ → List α) (t i : ℕ) : ℕ × ℕ :=
  (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens t) fun i => (gens t i).length).getD i (0, 0)

variable {α : Type*} (gens : ℕ → ℕ → List α)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount_zero : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 0 = 1 := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_lt {t i : ℕ} (hi : i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens (t + 1)) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens t i).1 < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens t ∧ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens t i).2 < (gens t (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens t i).1).length := by
  have hmem : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens t i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens t) fun i => (gens t i).length := by
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_indexPairs.1 hmem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.exists_parent_eq {t i l : ℕ} (hi : i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens t) (hl : l < (gens t i).length) :
    ∃ i' < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens (t + 1), _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens t i' = (i, l) := by
  have hmem : (i, l) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens t) fun i => (gens t i).length :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_indexPairs.2 ⟨hi, hl⟩
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨n, hn, ?_⟩
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent
  rw [List.getD_eq_getElem _ _ hn]
  exact he

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs_one (len : ℕ → ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs 1 len = (List.range (len 0)).map fun l => (0, l) := by
  simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount_one : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 1 = (gens 0 0).length := by
  simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_zero {i : ℕ} (hi : i < (gens 0 0).length) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 0 i = (0, i) := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent
  have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 0 = 1 := rfl
  rw [h1, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs_one]
  have hl : i < ((List.range (gens 0 0).length).map fun l => ((0 : ℕ), l)).length := by
    simpa using hi
  rw [List.getD_eq_getElem _ _ hl]
  simp

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ParentIndices
