import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIdealDefinedOverForm_setOf_mul_inclusion_mem (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) {L : FunctionFieldForm g K} {A : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOverForm L A) {I : Set K} (hI : IsIdealDefinedOverForm L A I) (t : L.FormField) :
    IsIdealDefinedOverForm L A {x | x ∈ A ∧ x * L.incl t ∈ I} := by
  by_cases ht : t = 0
  · have h : {x | x ∈ A ∧ x * L.incl t ∈ I} = (A : Set K) := by
      ext x
      constructor
      · rintro ⟨hx, -⟩; exact hx
      · intro hx; refine ⟨hx, ?_⟩; rw [ht, map_zero, mul_zero]; exact zero_mem_of_isIdealDefinedOverForm hI
    rw [h]; exact isIdealDefinedOverForm_self L A
  have ht' : L.incl t ≠ 0 := by rw [map_ne_zero]; exact ht
  ext x
  constructor
  · rintro ⟨hxA, hxt⟩
    obtain ⟨n, c, u, hc, hu, hx1⟩ := exists_sum_eq_of_mem_of_isIdealDefinedOverForm hA hI hxt
    obtain ⟨n', d, w, hd, hw, hx2⟩ := exists_sum_eq_of_mem_of_isIdealDefinedOverForm hA (isIdealDefinedOverForm_self L A) hxA
    have hx2' : x * L.incl t = ∑ q, algebraMap g.Eb K (d q) * L.incl (w q * t) := by
      rw [hx2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul]; ring
    obtain ⟨m, e, U, he, hxe, hU1, hU2⟩ := exists_common_refinement_of_sum_eq hS hL L c hc u d hd (fun q => w q * t) _ hx1 hx2'
    choose b' hb' hbU using hU2
    set X : Fin (m + 1) → L.FormField := fun j => ∑ q, b' j q * w q with hX
    have hUX : ∀ j, U j = X j * t := by
      intro j; rw [hbU j, hX, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hxX : x = ∑ j, algebraMap g.Eb K (e j) * L.incl (X j) := by
      apply mul_right_cancel₀ ht'
      rw [hxe, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hUX j, map_mul]; ring
    rw [hxX]
    refine sum_algebraMap_mul_inclusion_mem_span L A _ e he X fun j => ⟨?_, ?_⟩
    · exact sum_mul_mem_restrictSet L A (A : Set K) (isIdealDefinedOverForm_self L A) (b' j) (hb' j) w hw
    · obtain ⟨b, hb, hbU⟩ := hU1 j
      have h := sum_mul_mem_restrictSet L A I hI b hb u hu
      rw [← hbU, hUX j] at h
      show L.incl (X j) * L.incl t ∈ I
      rw [← map_mul]; exact h
  · intro hx
    change x ∈ (Submodule.span A (L.incl '' L.restrictSet {x | x ∈ A ∧ x * L.incl t ∈ I}) : Set K) at hx
    exact mem_of_mem_span_of_subset_closed A {x | x ∈ A ∧ x * L.incl t ∈ I} _ ⟨A.zero_mem, by rw [zero_mul]; exact zero_mem_of_isIdealDefinedOverForm hI⟩
      (fun x hx y hy => ⟨A.add_mem hx.1 hy.1, by rw [add_mul]; exact add_mem_of_isIdealDefinedOverForm hI hx.2 hy.2⟩)
      (fun r hr x hx => ⟨A.mul_mem hr hx.1, by rw [mul_assoc]; exact mul_mem_of_isIdealDefinedOverForm hI hr hx.2⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

theorem isIdealDefinedOverForm_colon (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) {L : FunctionFieldForm g K} {A : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOverForm L A) {I : Set K} (hI : IsIdealDefinedOverForm L A I) (s : Finset L.FormField) :
    IsIdealDefinedOverForm L A (colon A I (L.extendIdeal A (s : Set L.FormField))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : colon A I (L.extendIdeal A ((∅ : Finset L.FormField) : Set L.FormField)) = (A : Set K) := by
      ext x
      constructor
      · rintro ⟨hx, -⟩; exact hx
      · intro hx
        refine ⟨hx, fun j hj => ?_⟩
        change j ∈ (Submodule.span A (L.incl '' ((∅ : Finset L.FormField) : Set L.FormField)) : Set K) at hj
        have hj0 : j = 0 := by simpa using hj
        rw [hj0, mul_zero]; exact zero_mem_of_isIdealDefinedOverForm hI
    rw [h]; exact isIdealDefinedOverForm_self L A
  | insert t s _ ih =>
    have h : colon A I (L.extendIdeal A ((insert t s : Finset L.FormField) : Set L.FormField)) =
        colon A I (L.extendIdeal A (s : Set L.FormField)) ∩ {x | x ∈ A ∧ x * L.incl t ∈ I} := by
      ext x
      constructor
      · rintro ⟨hxA, hx⟩
        refine ⟨⟨hxA, fun j hj => hx j ?_⟩, hxA, hx _ ?_⟩
        · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert t s))) hj
        · exact Submodule.subset_span ⟨t, Finset.mem_coe.mpr (Finset.mem_insert_self t s), rfl⟩
      · rintro ⟨⟨hxA, hx⟩, -, hxt⟩
        refine ⟨hxA, fun j hj => ?_⟩
        change j ∈ (Submodule.span A (L.incl '' ((insert t s : Finset L.FormField) : Set L.FormField)) : Set K) at hj
        exact mem_of_mem_span_of_subset_closed A {j | x * j ∈ I} _ (by show x * 0 ∈ I; rw [mul_zero]; exact zero_mem_of_isIdealDefinedOverForm hI)
          (fun a ha b hb => by show x * (a + b) ∈ I; rw [mul_add]; exact add_mem_of_isIdealDefinedOverForm hI ha hb)
          (fun r hr a ha => by show x * (r * a) ∈ I; rw [mul_left_comm]; exact mul_mem_of_isIdealDefinedOverForm hI hr ha)
          (by
            rintro _ ⟨y, hy, rfl⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
            · exact hxt
            · exact hx _ (Submodule.subset_span ⟨y, Finset.mem_coe.mpr hy, rfl⟩)) j hj
    rw [h]
    exact isIdealDefinedOverForm_inter hS hL hA ih (isIdealDefinedOverForm_setOf_mul_inclusion_mem hS hL hA hI t)

end

theorem idealFormStableInterColonComap_of_split_of_linearIndep (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) : IdealFormStableInterColonComap.{u} := by
  intro kk _ g K _ _ L A A' hA hA' hAA'
  refine ⟨fun I J _ _ hI hJ => ⟨isIdealDefinedOverForm_inter hS hL hA hI hJ, ?_⟩, fun I' _ hI' => isIdealDefinedOverForm_inter_of_le hS hL hA hA' hAA' hI'⟩
  rintro ⟨s, rfl⟩
  exact isIdealDefinedOverForm_colon hS hL hA hI s

theorem idealFormStableInterColonComap : IdealFormStableInterColonComap.{u} := idealFormStableInterColonComap_of_split_of_linearIndep integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField

end Desingularization.SemistableReduction.LevelIdeals
