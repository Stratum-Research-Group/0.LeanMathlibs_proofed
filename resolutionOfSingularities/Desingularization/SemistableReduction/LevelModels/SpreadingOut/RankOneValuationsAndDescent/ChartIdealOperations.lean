import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealDefinedOver
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIdealDefinedOver_setOf_mul_embedding_mem (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) {L : FunctionFieldForm g K} {A : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOver L A) {I : Set K} (hI : IsIdealDefinedOver L A I) (t : L.formField) :
    IsIdealDefinedOver L A {x | x ∈ A ∧ x * L.incl t ∈ I} := by
  by_cases ht : t = 0
  · have h : {x | x ∈ A ∧ x * L.incl t ∈ I} = (A : Set K) := by
      ext x
      constructor
      · rintro ⟨hx, -⟩; exact hx
      · intro hx; refine ⟨hx, ?_⟩; rw [ht, map_zero, mul_zero]; exact zero_mem_of_isIdealDefinedOver hI
    rw [h]; exact isIdealDefinedOver_self L A
  have ht' : L.incl t ≠ 0 := by rw [map_ne_zero]; exact ht
  ext x
  constructor
  · rintro ⟨hxA, hxt⟩
    obtain ⟨n, c, u, hc, hu, hx1⟩ := exists_sum_embedding_of_mem_of_isIdealDefinedOver hA hI hxt
    obtain ⟨n', d, w, hd, hw, hx2⟩ := exists_sum_embedding_of_mem_of_isIdealDefinedOver hA (isIdealDefinedOver_self L A) hxA
    have hx2' : x * L.incl t = ∑ q, algebraMap g.Eb K (d q) * L.incl (w q * t) := by
      rw [hx2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul]; ring
    obtain ⟨m, e, U, he, hxe, hU1, hU2⟩ := exists_common_combination_of_sum_eq_sum hS hL L c hc u d hd (fun q => w q * t) _ hx1 hx2'
    choose b' hb' hbU using hU2
    set X : Fin (m + 1) → L.formField := fun j => ∑ q, b' j q * w q with hX
    have hUX : ∀ j, U j = X j * t := by
      intro j; rw [hbU j, hX, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hxX : x = ∑ j, algebraMap g.Eb K (e j) * L.incl (X j) := by
      apply mul_right_cancel₀ ht'
      rw [hxe, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hUX j, map_mul]; ring
    rw [hxX]
    refine sum_mul_embedding_mem_span L A _ e he X fun j => ⟨?_, ?_⟩
    · exact sum_mul_mem_comapSet L A (A : Set K) (isIdealDefinedOver_self L A) (b' j) (hb' j) w hw
    · obtain ⟨b, hb, hbU⟩ := hU1 j
      have h := sum_mul_mem_comapSet L A I hI b hb u hu
      rw [← hbU, hUX j] at h
      show L.incl (X j) * L.incl t ∈ I
      rw [← map_mul]; exact h
  · intro hx
    change x ∈ (Submodule.span A (L.incl '' L.comapSet {x | x ∈ A ∧ x * L.incl t ∈ I}) : Set K) at hx
    exact mem_of_mem_span_of_subset A {x | x ∈ A ∧ x * L.incl t ∈ I} _ ⟨A.zero_mem, by rw [zero_mul]; exact zero_mem_of_isIdealDefinedOver hI⟩
      (fun x hx y hy => ⟨A.add_mem hx.1 hy.1, by rw [add_mul]; exact add_mem_of_isIdealDefinedOver hI hx.2 hy.2⟩)
      (fun r hr x hx => ⟨A.mul_mem hr hx.1, by rw [mul_assoc]; exact mul_mem_of_isIdealDefinedOver hI hr hx.2⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

theorem isIdealDefinedOver_colonIn_of_isChartDefinedOver (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) {L : FunctionFieldForm g K} {A : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOver L A) {I : Set K} (hI : IsIdealDefinedOver L A I) (s : Finset L.formField) :
    IsIdealDefinedOver L A (colonIn A I (L.spanImage A (s : Set L.formField))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : colonIn A I (L.spanImage A ((∅ : Finset L.formField) : Set L.formField)) = (A : Set K) := by
      ext x
      constructor
      · rintro ⟨hx, -⟩; exact hx
      · intro hx
        refine ⟨hx, fun j hj => ?_⟩
        change j ∈ (Submodule.span A (L.incl '' ((∅ : Finset L.formField) : Set L.formField)) : Set K) at hj
        have hj0 : j = 0 := by simpa using hj
        rw [hj0, mul_zero]; exact zero_mem_of_isIdealDefinedOver hI
    rw [h]; exact isIdealDefinedOver_self L A
  | insert t s _ ih =>
    have h : colonIn A I (L.spanImage A ((insert t s : Finset L.formField) : Set L.formField)) =
        colonIn A I (L.spanImage A (s : Set L.formField)) ∩ {x | x ∈ A ∧ x * L.incl t ∈ I} := by
      ext x
      constructor
      · rintro ⟨hxA, hx⟩
        refine ⟨⟨hxA, fun j hj => hx j ?_⟩, hxA, hx _ ?_⟩
        · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert t s))) hj
        · exact Submodule.subset_span ⟨t, Finset.mem_coe.mpr (Finset.mem_insert_self t s), rfl⟩
      · rintro ⟨⟨hxA, hx⟩, -, hxt⟩
        refine ⟨hxA, fun j hj => ?_⟩
        change j ∈ (Submodule.span A (L.incl '' ((insert t s : Finset L.formField) : Set L.formField)) : Set K) at hj
        exact mem_of_mem_span_of_subset A {j | x * j ∈ I} _ (by show x * 0 ∈ I; rw [mul_zero]; exact zero_mem_of_isIdealDefinedOver hI)
          (fun a ha b hb => by show x * (a + b) ∈ I; rw [mul_add]; exact add_mem_of_isIdealDefinedOver hI ha hb)
          (fun r hr a ha => by show x * (r * a) ∈ I; rw [mul_left_comm]; exact mul_mem_of_isIdealDefinedOver hI hr ha)
          (by
            rintro _ ⟨y, hy, rfl⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
            · exact hxt
            · exact hx _ (Submodule.subset_span ⟨y, Finset.mem_coe.mpr hy, rfl⟩)) j hj
    rw [h]
    exact isIdealDefinedOver_inter_of_isChartDefinedOver hS hL hA ih (isIdealDefinedOver_setOf_mul_embedding_mem hS hL hA hI t)

end

theorem chartIdealOperationsDefinedOver_of_linearDisjointSymm (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) : ChartIdealOperationsDefinedOver.{u} := by
  intro kk _ g K _ _ L A A' hA hA' hAA'
  refine ⟨fun I J _ _ hI hJ => ⟨isIdealDefinedOver_inter_of_isChartDefinedOver hS hL hA hI hJ, ?_⟩, fun I' _ hI' => isIdealDefinedOver_inter_subalgebra_of_le hS hL hA hA' hAA' hI'⟩
  rintro ⟨s, rfl⟩
  exact isIdealDefinedOver_colonIn_of_isChartDefinedOver hS hL hA hI s

theorem chartIdealOperationsDefinedOver : ChartIdealOperationsDefinedOver.{u} := chartIdealOperationsDefinedOver_of_linearDisjointSymm existsFreeBasisStartingWithOne linearDisjoint_symm

end Desingularization.SemistableReduction.LevelSubrings
