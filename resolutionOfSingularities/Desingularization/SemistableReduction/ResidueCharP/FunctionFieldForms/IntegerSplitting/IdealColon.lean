import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIdealDefinedOverForm_setOf_mul_inclusion_mem (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hL : LinearIndepOverFieldFormOverSubfield.{u}) {L : FunctionFieldFormOver g B K} {A : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOverForm L A) {I : Set K} (hI : IsIdealDefinedOverForm L A I) (t : L.FormField) :
    IsIdealDefinedOverForm L A {x | x ∈ A ∧ x * L.incl t ∈ I} := by
  by_cases ht : t = 0
  · have h : {x | x ∈ A ∧ x * L.incl t ∈ I} = (A : Set K) := by
      ext x
      constructor
      · rintro ⟨hx, -⟩
        exact hx
      · intro hx
        refine ⟨hx, ?_⟩
        rw [ht, map_zero, mul_zero]
        exact zero_mem_of_isIdealDefinedOverForm hI
    rw [h]
    exact isIdealDefinedOverForm_self L A
  have ht' : L.incl t ≠ 0 := by
    rw [map_ne_zero]
    exact ht
  ext x
  constructor
  · rintro ⟨hxA, hxt⟩
    obtain ⟨n, c, u, hc, hu, hx1⟩ := exists_sum_restrictSet_of_mem hA hI hxt
    obtain ⟨n', d, w, hd, hw, hx2⟩ := exists_sum_restrictSet_of_mem hA (isIdealDefinedOverForm_self L A) hxA
    have hx2' : x * L.incl t = ∑ q, algebraMap g.Eb K (d q) * L.incl (w q * t) := by
      rw [hx2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul]
      ring
    obtain ⟨m, e, U, he, hxe, hU1, hU2⟩ := exists_common_refinement_of_integer_combinations hS hL L c hc u d hd (fun q => w q * t) _ hx1 hx2'
    choose b' hb' hbU using hU2
    set X : Fin (m + 1) → L.FormField := fun j => ∑ q, b' j q * w q with hX
    have hUX : ∀ j, U j = X j * t := by
      intro j
      rw [hbU j, hX, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hxX : x = ∑ j, algebraMap g.Eb K (e j) * L.incl (X j) := by
      apply mul_right_cancel₀ ht'
      rw [hxe, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hUX j, map_mul]
      ring
    rw [hxX]
    refine sum_algebraMap_mul_inclusion_mem_span L A _ e he X fun j => ⟨?_, ?_⟩
    · exact sum_integerImage_mul_mem_restrictSet L A (A : Set K) (isIdealDefinedOverForm_self L A) (b' j) (hb' j) w hw
    · obtain ⟨b, hb, hbU⟩ := hU1 j
      have h := sum_integerImage_mul_mem_restrictSet L A I hI b hb u hu
      rw [← hbU, hUX j] at h
      show L.incl (X j) * L.incl t ∈ I
      rw [← map_mul]
      exact h
  · intro hx
    change x ∈ (Submodule.span A (L.incl '' L.restrictSet {x | x ∈ A ∧ x * L.incl t ∈ I}) : Set K) at hx
    exact mem_of_mem_span_of_closed A {x | x ∈ A ∧ x * L.incl t ∈ I} _ ⟨A.zero_mem, by rw [zero_mul]; exact zero_mem_of_isIdealDefinedOverForm hI⟩
      (fun x hx y hy => ⟨A.add_mem hx.1 hy.1, by rw [add_mul]; exact add_mem_of_isIdealDefinedOverForm hI hx.2 hy.2⟩)
      (fun r hr x hx => ⟨A.mul_mem hr hx.1, by rw [mul_assoc]; exact mul_mem_of_isIdealDefinedOverForm hI hr hx.2⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

end

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
