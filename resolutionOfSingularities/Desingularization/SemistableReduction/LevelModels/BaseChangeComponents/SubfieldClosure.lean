import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ClosureEqTopSums
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents
open Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_of_embedding_eq_sum (L : FunctionFieldForm g K) (F : Subfield L.formField)
    (hE : ∀ y : L.formField, (∃ x ∈ L.E, L.incl y = algebraMap g.Eb K x) → y ∈ F) :
    ∀ (n : ℕ) (x : L.formField) (c : Fin n → g.Eb) (f : Fin n → L.formField), (∀ i, f i ∈ F) →
      L.incl x = ∑ i, algebraMap g.Eb K (c i) * L.incl (f i) → x ∈ F := by
  intro n
  induction n with
  | zero =>
    intro x c f _ hx
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hx
    rw [(map_eq_zero L.incl).1 hx]; exact F.zero_mem
  | succ n ih =>
    intro x c f hf hx
    obtain ⟨e, heE, ⟨i₁, hi₁⟩, hrel⟩ := L.ld (n + 2) (Fin.cons x f) (Fin.cons (-1) c) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hx]; simp) ⟨0, by simp⟩
    rw [Fin.sum_univ_succ] at hrel
    simp only [Fin.cons_zero, Fin.cons_succ] at hrel
    choose y hy using fun i => L.base (e i) (heE i)
    have hyF : ∀ i, y i ∈ F := fun i => hE _ ⟨e i, heE i, hy i⟩
    by_cases h0 : e 0 = 0
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), e i₀.succ ≠ 0 := by
        refine Fin.cases (fun h => absurd h0 h) (fun i h => ⟨i, h⟩) i₁ hi₁
      rw [h0, map_zero, zero_mul, zero_add, Fin.sum_univ_succAbove _ i₀] at hrel
      have ha : algebraMap g.Eb K (e i₀.succ) ≠ 0 := (map_ne_zero _).2 hi₀
      have hfi : L.incl (f i₀) = - ∑ l, algebraMap g.Eb K (e (i₀.succAbove l).succ / e i₀.succ) * L.incl (f (i₀.succAbove l)) := by
        have h1 : algebraMap g.Eb K (e i₀.succ) * L.incl (f i₀) =
            - ∑ l, algebraMap g.Eb K (e (i₀.succAbove l).succ) * L.incl (f (i₀.succAbove l)) := eq_neg_of_add_eq_zero_left hrel
        rw [← mul_right_inj' ha, h1, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_div₀]; field_simp
      refine ih x (fun l => c (i₀.succAbove l) - c i₀ * (e (i₀.succAbove l).succ / e i₀.succ)) (fun l => f (i₀.succAbove l))
        (fun l => hf _) ?_
      rw [hx, Fin.sum_univ_succAbove _ i₀, hfi, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, map_mul]; ring
    · have hy0 : y 0 ≠ 0 := fun h => h0 (by
        have := hy 0; rw [h, map_zero] at this; exact ((map_eq_zero _).1 this.symm))
      have hz : y 0 * x + ∑ i : Fin (n + 1), y i.succ * f i = 0 := by
        apply L.incl.injective
        rw [map_zero, map_add, map_mul, map_sum, hy 0, ← hrel]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hy]
      have hx' : x = - (∑ i : Fin (n + 1), y i.succ * f i) / y 0 := by
        rw [eq_div_iff hy0, mul_comm]; exact eq_neg_of_add_eq_zero_left hz
      rw [hx']
      exact F.div_mem (F.neg_mem (F.sum_mem fun i _ => F.mul_mem (hyF _) (hf i))) (hyF 0)

theorem subfield_eq_top_of_closure_eq_top (L : FunctionFieldForm g K) (F : Subfield L.formField)
    (hE : ∀ y : L.formField, (∃ x ∈ L.E, L.incl y = algebraMap g.Eb K x) → y ∈ F)
    (htop : Subfield.closure ((F.map L.incl : Set K) ∪ Set.range (algebraMap g.Eb K)) = ⊤) : F = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hE₀ : ∀ z ∈ g.E₀, algebraMap g.Eb K z ∈ F.map L.incl := fun z hz => by
    obtain ⟨y, hy⟩ := L.base z (L.le hz)
    exact ⟨y, hE y ⟨z, L.le hz, hy⟩, hy⟩
  obtain ⟨n, c, f, hx⟩ := exists_eq_sum_mul_of_closure_eq_top (F.map L.incl) hE₀ htop (L.incl x)
  choose f' hf'F hf' using fun i => (f i).2
  exact mem_of_embedding_eq_sum L F hE n x c f' hf'F (by
    rw [hx]; exact Finset.sum_congr rfl fun i _ => by rw [hf' i]; rfl)

end Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents
