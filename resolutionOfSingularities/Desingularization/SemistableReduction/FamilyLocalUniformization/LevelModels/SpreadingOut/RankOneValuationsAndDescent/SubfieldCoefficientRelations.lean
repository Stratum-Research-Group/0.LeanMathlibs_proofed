import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_subfield_coeffs_sum_eq_zero_of_sum_eq_zero {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) :
    ∀ (n : ℕ) (a : Fin n → g.Eb) (b : Fin n → L.formField), (∀ i, g.vE (a i) ≤ 1) →
    ∑ i, algebraMap g.Eb K (a i) * L.incl (b i) = 0 →
    ∃ ε : Fin n → g.Eb, (∀ i, ε i ∈ L.E ∧ g.vE (ε i) ≤ 1 ∧ g.vE (ε i - a i) < 1) ∧
      ∑ i, algebraMap g.Eb K (ε i) * L.incl (b i) = 0 := by
  intro n
  induction n with
  | zero => intro a b _ _; exact ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ n ih =>
    intro a b ha hrel
    by_cases hall : ∀ i, a i = 0
    · exact ⟨fun _ => 0, fun i => ⟨zero_mem _, by simp, by simp [hall i]⟩, by simp⟩
    · push Not at hall
      obtain ⟨e, heE, ⟨i1, hi1⟩, hsum⟩ := L.ld (n + 1) b a hrel hall
      obtain ⟨i0, hmax⟩ := Finite.exists_max (fun i => g.vE (e i))
      have he0 : e i0 ≠ 0 := by
        intro h
        have h1 := hmax i1
        simp only [h, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h1
        exact hi1 h1
      have hv0 : g.vE (e i0) ≠ 0 := (Valuation.ne_zero_iff _).2 he0
      obtain ⟨e', he'def⟩ : ∃ e' : Fin (n + 1) → g.Eb, ∀ i, e' i = e i / e i0 := ⟨_, fun _ => rfl⟩
      have he'E : ∀ i, e' i ∈ L.E := fun i => by rw [he'def]; exact div_mem (heE i) (heE i0)
      have he'1 : ∀ i, g.vE (e' i) ≤ 1 := fun i => by
        rw [he'def, map_div₀]; exact div_le_one_of_le₀ (hmax i) zero_le
      have he'0 : e' i0 = 1 := by rw [he'def]; exact div_self he0
      have hsum' : ∑ i, algebraMap g.Eb K (e' i) * L.incl (b i) = 0 := by
        have : ∑ i, algebraMap g.Eb K (e' i) * L.incl (b i) =
            (algebraMap g.Eb K (e i0))⁻¹ * ∑ i, algebraMap g.Eb K (e i) * L.incl (b i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [he'def, map_div₀]; ring
        rw [this, hsum, mul_zero]
      rw [Fin.sum_univ_succAbove _ i0] at hrel hsum'
      rw [he'0, map_one, one_mul] at hsum'
      have hb0 : L.incl (b i0) =
          - ∑ i, algebraMap g.Eb K (e' (i0.succAbove i)) * L.incl (b (i0.succAbove i)) :=
        eq_neg_of_add_eq_zero_left hsum'
      have hassoc : ∀ c : g.Eb, ∑ i : Fin n, (algebraMap g.Eb K c * algebraMap g.Eb K (e' (i0.succAbove i))) *
          L.incl (b (i0.succAbove i)) =
          algebraMap g.Eb K c * ∑ i, algebraMap g.Eb K (e' (i0.succAbove i)) * L.incl (b (i0.succAbove i)) := by
        intro c
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      have hrel' : ∑ i : Fin n, algebraMap g.Eb K (a (i0.succAbove i) - a i0 * e' (i0.succAbove i)) *
          L.incl (b (i0.succAbove i)) = 0 := by
        rw [hb0] at hrel
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
        rw [hassoc]
        linear_combination hrel
      obtain ⟨ε', hε', hsumε⟩ := ih _ _ (fun i => (g.vE.map_sub _ _).trans
        (max_le (ha _) (by rw [map_mul]; exact mul_le_one' (ha i0) (he'1 _)))) hrel'
      obtain ⟨α, hα⟩ := g.res (a i0) (ha i0)
      refine ⟨i0.insertNth (α := fun _ => g.Eb) (algebraMap kk g.Eb α)
        (fun i => ε' i + algebraMap kk g.Eb α * e' (i0.succAbove i)), ?_, ?_⟩
      · rw [Fin.forall_iff_succAbove i0]
        constructor
        · rw [Fin.insertNth_apply_same]
          exact ⟨L.E.algebraMap_mem α, g.valuation_algebraMap_le_one α, by rw [Valuation.map_sub_swap]; exact hα⟩
        · intro i
          rw [Fin.insertNth_apply_succAbove]
          refine ⟨add_mem (hε' i).1 (mul_mem (L.E.algebraMap_mem α) (he'E _)), ?_, ?_⟩
          · exact (g.vE.map_add _ _).trans
              (max_le (hε' i).2.1 (by rw [map_mul]; exact mul_le_one' (g.valuation_algebraMap_le_one α) (he'1 _)))
          · have : ε' i + algebraMap kk g.Eb α * e' (i0.succAbove i) - a (i0.succAbove i) =
                (ε' i - (a (i0.succAbove i) - a i0 * e' (i0.succAbove i))) +
                (algebraMap kk g.Eb α - a i0) * e' (i0.succAbove i) := by ring
            rw [this]
            refine Valuation.map_add_lt _ (hε' i).2.2 ?_
            rw [map_mul, Valuation.map_sub_swap]
            exact lt_of_le_of_lt (mul_le_of_le_one_right' (he'1 _)) hα
      · rw [Fin.sum_univ_succAbove _ i0]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [hb0]
        simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib]
        rw [hassoc]
        linear_combination hsumε

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
