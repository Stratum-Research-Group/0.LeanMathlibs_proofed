import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

open Finset

theorem linearIndepOverFieldFormOverSubfield : LinearIndepOverFieldFormOverSubfield.{u} := by
  intro kk _ g B K _ _ L m
  induction m with
  | zero => intro e y _ _ j; exact j.elim0
  | succ m ih =>
    intro e y he hrel
    have he0 : e 0 ≠ 0 := by
      intro h0
      have h1 := he (Pi.single 0 1)
        (by intro j; by_cases hj : j = 0
            · subst hj; simp only [Pi.single_eq_same]; exact L.E.one_mem
            · rw [Pi.single_eq_of_ne hj]; exact L.E.zero_mem)
        (by simp [Pi.single_apply, h0]) 0
      simp at h1
    obtain ⟨a, haE, ⟨j0, hj0⟩, hrel'⟩ := L.ld (m+1) y e hrel ⟨0, he0⟩
    set b : Fin m → g.Eb := fun j => a (j0.succAbove j) / a j0 with hb
    have hbE : ∀ j, b j ∈ L.E := fun j => L.E.div_mem (haE _) (haE _)
    set e' : Fin m → g.Eb := fun j => e (j0.succAbove j) - e j0 * b j with he'
    have hind : LinearIndepOverLevelFieldOverSubfield L.toDiscreteSubfieldOver e' := by
      intro d hd hsum j
      have hD := he (Fin.insertNth j0 (-(∑ k, d k * b k)) d)
        (by
          intro i
          refine Fin.succAboveCases j0 ?_ ?_ i
          · simp only [Fin.insertNth_apply_same]
            exact L.E.neg_mem (L.E.sum_mem fun k _ => L.E.mul_mem (hd k) (hbE k))
          · intro k; simp only [Fin.insertNth_apply_succAbove]; exact hd k)
        (by
          rw [Fin.sum_univ_succAbove _ j0]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have : ∑ k, d k * e' k = ∑ k, d k * e (j0.succAbove k) - (∑ k, d k * b k) * e j0 := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [he']; ring
          rw [hsum] at this
          linear_combination -this)
        (j0.succAbove j)
      simpa only [Fin.insertNth_apply_succAbove] using hD
    have hA0 : algebraMap g.Eb K (a j0) ≠ 0 := by
      rw [map_ne_zero]; exact hj0
    rw [Fin.sum_univ_succAbove _ j0] at hrel hrel'
    have hrel'' : ∑ j, algebraMap g.Eb K (e' j) * L.incl (y (j0.succAbove j)) = 0 := by
      have h2 : ∑ j, algebraMap g.Eb K (e' j) * L.incl (y (j0.succAbove j)) =
          ∑ j, algebraMap g.Eb K (e (j0.succAbove j)) * L.incl (y (j0.succAbove j)) -
            algebraMap g.Eb K (e j0) / algebraMap g.Eb K (a j0) *
              ∑ j, algebraMap g.Eb K (a (j0.succAbove j)) * L.incl (y (j0.succAbove j)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [he', hb, map_sub, map_mul, map_div₀]; ring
      have h3 : ∑ j, algebraMap g.Eb K (a (j0.succAbove j)) * L.incl (y (j0.succAbove j)) =
          -(algebraMap g.Eb K (a j0) * L.incl (y j0)) := by linear_combination hrel'
      rw [h2, h3]
      field_simp
      linear_combination hrel
    have hy := ih e' (fun j => y (j0.succAbove j)) hind hrel''
    have hy0 : y j0 = 0 := by
      simp only [hy, map_zero, mul_zero, Finset.sum_const_zero, add_zero] at hrel'
      have := (mul_eq_zero.mp hrel').resolve_left hA0
      exact L.incl.injective (by rw [this, map_zero])
    intro j
    refine Fin.succAboveCases j0 ?_ ?_ j
    · exact hy0
    · exact hy

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
