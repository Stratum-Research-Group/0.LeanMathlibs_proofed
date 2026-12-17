import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ParentIndexing
universe u

section

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex {α : Type u} (f : α → List α) : List α → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | a :: L, i => if i < (f a).length then (0, i) else ((flatMapIndex f L (i - (f a).length)).1 + 1,
      (flatMapIndex f L (i - (f a).length)).2)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex_spec {α : Type u} [Inhabited α] (f : α → List α) : ∀ (L : List α) (i : ℕ),
    i < (L.flatMap f).length →
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f L i).1 < L.length ∧ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f L i).2 < (f L[(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f L i).1]!).length ∧
      (L.flatMap f)[i]! = (f L[(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f L i).1]!)[(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f L i).2]!
  | [], i, h => by simp at h
  | a :: L, i, h => by
    rw [List.flatMap_cons, List.length_append] at h
    by_cases hi : i < (f a).length
    · have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f (a :: L) i = (0, i) := by simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex, hi, if_true]
      rw [e]
      refine ⟨by simp, by simpa using hi, ?_⟩
      simp only [List.flatMap_cons, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi,
        List.getElem?_cons_zero, Option.getD_some]
    · have hi' : i - (f a).length < (L.flatMap f).length := by omega
      have ih := flatMapIndex_spec f L (i - (f a).length) hi'
      have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f (a :: L) i = ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f L (i - (f a).length)).1 + 1,
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f L (i - (f a).length)).2) := by simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex, hi, if_false]
      rw [e]
      refine ⟨by simpa using ih.1, ?_, ?_⟩
      · have h2 := ih.2.1
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ] at h2 ⊢
        exact h2
      · have h3 := ih.2.2
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ] at h3 ⊢
        rw [List.flatMap_cons, List.getElem?_append_right (by omega)]
        exact h3

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_flatMapIndex_eq {α : Type u} [Inhabited α] (f : α → List α) : ∀ (L : List α) (j : ℕ), j < L.length →
    ∀ l < (f L[j]!).length, ∃ i < (L.flatMap f).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex f L i = (j, l)
  | [], j, hj, _, _ => by simp at hj
  | a :: L, 0, _, l, hl => by
    have hl' : l < (f a).length := by simpa using hl
    refine ⟨l, ?_, ?_⟩
    · rw [List.flatMap_cons, List.length_append]; omega
    · simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex, hl', if_true]
  | a :: L, j + 1, hj, l, hl => by
    have hj' : j < L.length := by simpa using hj
    have hl' : l < (f L[j]!).length := by
      simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ] using hl
    have ih := exists_flatMapIndex_eq f L j hj' l hl'
    refine ih.elim fun i hi => ?_
    refine ⟨(f a).length + i, ?_, ?_⟩
    · rw [List.flatMap_cons, List.length_append]; omega
    · have hn : ¬ ((f a).length + i < (f a).length) := by omega
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex, hn, if_false, Nat.add_sub_cancel_left, hi.2]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_parent_indexing : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ListTreeParentIndexing.{u} := by
  intro α _ L₀ ch
  refine ⟨fun d => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex (ch d) (Nat.rec L₀ (fun d L => L.flatMap (ch d)) d), fun d => ⟨?_, ?_⟩⟩
  · intro i hi
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.flatMapIndex_spec (ch d) _ i hi
  · intro j hj l hl
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_flatMapIndex_eq (ch d) _ j hj l hl

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ParentIndexing
