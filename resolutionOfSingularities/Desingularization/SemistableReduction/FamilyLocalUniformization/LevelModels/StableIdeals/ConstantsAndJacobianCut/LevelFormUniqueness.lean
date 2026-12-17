import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MatchedSemistableRefinement
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem exists_sum_with_coeffs_mem_of_fieldRange_le {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L₁ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (hle : L₁.incl.fieldRange ≤ L.incl.fieldRange) (x' : L.formField) :
    ∀ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L₁.formField), L.incl x' = ∑ i, algebraMap g.Eb K (c i) * L₁.incl (f i) →
      ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L₁.formField), (∀ i, c i ∈ L.E) ∧
        L.incl x' = ∑ i, algebraMap g.Eb K (c i) * L₁.incl (f i) := by
  intro n
  induction n with
  | zero => intro c f h; exact ⟨0, c, f, fun i => i.elim0, h⟩
  | succ m ih =>
    intro c f h
    have hex : ∀ i, ∃ y, L.incl y = L₁.incl (f i) := fun i =>
      RingHom.mem_fieldRange.1 (hle (RingHom.mem_fieldRange.2 ⟨f i, rfl⟩))
    choose f' hf' using hex
    obtain ⟨e, heE, hne, hsum⟩ := L.ld (m + 1 + 1) (Fin.cons x' f') (Fin.cons (-1) c)
      (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hf', map_neg, map_one]
        rw [h]; ring)
      ⟨0, by simp⟩
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ, hf'] at hsum
    by_cases h0 : e 0 = 0
    · obtain ⟨i, hi⟩ := hne
      obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), i = j.succ := by
        refine Fin.cases (fun hi => absurd h0 hi) (fun j _ => ⟨j, rfl⟩) i hi
      have haj : algebraMap g.Eb K (e j.succ) ≠ 0 := (map_ne_zero (algebraMap g.Eb K)).2 hi
      rw [h0, map_zero, zero_mul, zero_add, Fin.sum_univ_succAbove _ j] at hsum
      rw [Fin.sum_univ_succAbove _ j] at h
      have h1 : ∑ i : Fin m, algebraMap g.Eb K (e (j.succAbove i).succ) * L₁.incl (f (j.succAbove i)) =
          - (algebraMap g.Eb K (e j.succ) * L₁.incl (f j)) := by linear_combination hsum
      refine ih (fun i => c (j.succAbove i) - c j * (e j.succ)⁻¹ * e (j.succAbove i).succ) (fun i => f (j.succAbove i)) ?_
      have h2 : ∑ i : Fin m, algebraMap g.Eb K (c (j.succAbove i) - c j * (e j.succ)⁻¹ * e (j.succAbove i).succ) *
            L₁.incl (f (j.succAbove i)) =
          ∑ i : Fin m, algebraMap g.Eb K (c (j.succAbove i)) * L₁.incl (f (j.succAbove i)) -
            algebraMap g.Eb K (c j) * (algebraMap g.Eb K (e j.succ))⁻¹ *
              ∑ i : Fin m, algebraMap g.Eb K (e (j.succAbove i).succ) * L₁.incl (f (j.succAbove i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_sub, map_mul, map_inv₀]
        ring
      rw [h2, h1, h]
      field_simp
      ring
    · have ha0 : algebraMap g.Eb K (e 0) ≠ 0 := (map_ne_zero (algebraMap g.Eb K)).2 h0
      refine ⟨m + 1, fun i => -((e 0)⁻¹ * e i.succ), f,
        fun i => L.E.neg_mem (L.E.mul_mem (L.E.inv_mem (heE 0)) (heE i.succ)), ?_⟩
      have h2 : ∑ i : Fin (m + 1), algebraMap g.Eb K (-((e 0)⁻¹ * e i.succ)) * L₁.incl (f i) =
          - (algebraMap g.Eb K (e 0))⁻¹ * ∑ i : Fin (m + 1), algebraMap g.Eb K (e i.succ) * L₁.incl (f i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_neg, map_mul, map_inv₀]
        ring
      have h3 : ∑ i : Fin (m + 1), algebraMap g.Eb K (e i.succ) * L₁.incl (f i) = - (algebraMap g.Eb K (e 0) * L.incl x') := by
        linear_combination hsum
      rw [h2, h3]
      field_simp

theorem levelForm_unique : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormEqSpanOfLE.{u} := by
  intro kk _ g K _ _ L₁ L hle x
  have hle' : L₁.E ≤ L.E ∧ L₁.incl.fieldRange ≤ L.incl.fieldRange := hle
  constructor
  · rintro ⟨x', rfl⟩
    obtain ⟨n, c, f, h⟩ := L₁.gen (L.incl x')
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_with_coeffs_mem_of_fieldRange_le L₁ L hle'.2 x' n c f h
  · rintro ⟨n, c, f, hc, rfl⟩
    have : ∑ i, algebraMap g.Eb K (c i) * L₁.incl (f i) ∈ L.incl.fieldRange := by
      refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (hle'.2 (RingHom.mem_fieldRange.2 ⟨f i, rfl⟩))
      obtain ⟨y, hy⟩ := L.base (c i) (hc i)
      exact RingHom.mem_fieldRange.2 ⟨y, hy⟩
    exact RingHom.mem_fieldRange.1 this

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
