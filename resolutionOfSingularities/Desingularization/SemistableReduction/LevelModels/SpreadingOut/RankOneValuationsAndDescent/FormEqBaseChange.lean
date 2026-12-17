import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LinearDisjointness
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_sum_repr_with_coeffs_mem_subfield (L L' : FunctionFieldForm g K) (hle : ∀ y : L.formField, ∃ y' : L'.formField, L'.incl y' = L.incl y) (y' : L'.formField) :
    ∀ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L.formField), L'.incl y' = ∑ i, algebraMap g.Eb K (c i) * L.incl (f i) →
      ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L.formField), (∀ i, c i ∈ L'.E) ∧
        L'.incl y' = ∑ i, algebraMap g.Eb K (c i) * L.incl (f i) := by
  intro n
  induction n with
  | zero => intro c f h; exact ⟨0, c, f, fun i => i.elim0, h⟩
  | succ n ih =>
    intro c f h
    choose f' hf' using fun i => hle (f i)
    have hrel0 : ∑ j, algebraMap g.Eb K ((Fin.cons 1 (fun i => -c i) : Fin (n + 1 + 1) → g.Eb) j) *
        L'.incl ((Fin.cons y' f' : Fin (n + 1 + 1) → L'.formField) j) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hf', map_one, one_mul, map_neg, neg_mul, Finset.sum_neg_distrib]
      rw [h]; ring
    obtain ⟨e, heE, ⟨j, hj⟩, hrel⟩ := L'.ld (n + 1 + 1) _ _ hrel0 ⟨0, by simp⟩
    rw [Fin.sum_univ_succ] at hrel
    simp only [Fin.cons_zero, Fin.cons_succ, hf'] at hrel
    by_cases he0 : e 0 = 0
    · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (n + 1), e i0.succ ≠ 0 := by
        cases j using Fin.cases with
        | zero => exact absurd he0 hj
        | succ i => exact ⟨i, hj⟩
      rw [he0, map_zero, zero_mul, zero_add, Fin.sum_univ_succAbove _ i0] at hrel
      rw [Fin.sum_univ_succAbove _ i0] at h
      have hE0 : algebraMap g.Eb K (e i0.succ) ≠ 0 := by rw [map_ne_zero]; exact hi0
      refine ih (fun i => c (i0.succAbove i) - c i0 * (e (i0.succAbove i).succ / e i0.succ))
        (fun i => f (i0.succAbove i)) ?_
      have h2 : ∑ i : Fin n, algebraMap g.Eb K (c (i0.succAbove i) - c i0 * (e (i0.succAbove i).succ / e i0.succ)) *
            L.incl (f (i0.succAbove i)) =
          ∑ i : Fin n, algebraMap g.Eb K (c (i0.succAbove i)) * L.incl (f (i0.succAbove i)) -
            algebraMap g.Eb K (c i0) / algebraMap g.Eb K (e i0.succ) *
              ∑ i : Fin n, algebraMap g.Eb K (e (i0.succAbove i).succ) * L.incl (f (i0.succAbove i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_sub, map_mul, map_div₀]; ring
      have h3 : ∑ i : Fin n, algebraMap g.Eb K (e (i0.succAbove i).succ) * L.incl (f (i0.succAbove i)) =
          -(algebraMap g.Eb K (e i0.succ) * L.incl (f i0)) := by linear_combination hrel
      rw [h2, h3, h]
      field_simp
      ring
    · refine ⟨n + 1, fun i => -(e i.succ) / e 0, f, fun i => L'.E.div_mem (L'.E.neg_mem (heE _)) (heE _), ?_⟩
      have hE0 : algebraMap g.Eb K (e 0) ≠ 0 := by rw [map_ne_zero]; exact he0
      have h2 : ∑ i, algebraMap g.Eb K (-(e i.succ) / e 0) * L.incl (f i) =
          -(1 / algebraMap g.Eb K (e 0)) * ∑ i, algebraMap g.Eb K (e i.succ) * L.incl (f i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_neg, map_div₀]; ring
      have h3 : ∑ i, algebraMap g.Eb K (e i.succ) * L.incl (f i) = -(algebraMap g.Eb K (e 0) * L'.incl y') := by
        linear_combination hrel
      rw [h2, h3]
      field_simp

end

theorem form_eq_baseChange_of_le : FormEqBaseChangeOfLE.{u} := by
  intro kk _ g K _ _ L L' hle y'
  have h2 : L.incl.fieldRange ≤ L'.incl.fieldRange := hle.2
  have hle' : ∀ y : L.formField, ∃ y' : L'.formField, L'.incl y' = L.incl y := fun y =>
    RingHom.mem_fieldRange.mp (h2 (RingHom.mem_fieldRange.mpr ⟨y, rfl⟩))
  obtain ⟨n, c, f, h⟩ := L.gen (L'.incl y')
  exact exists_sum_repr_with_coeffs_mem_subfield L L' hle' y' n c f h

end Desingularization.SemistableReduction.LevelSubrings
