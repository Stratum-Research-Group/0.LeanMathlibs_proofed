import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegralRepresentationIntersection
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K)

theorem FunctionFieldForm.isIdealDefinedOverForm_span_of_subset (R : Subalgebra g.vE.integer K) {T : Set K}
    (hT : T ⊆ (Submodule.span R (L.incl '' L.restrictSet (Submodule.span R T : Set K)) : Set K)) :
    IsIdealDefinedOverForm L R (Submodule.span R T : Set K) :=
  Set.Subset.antisymm (fun x hx => Submodule.span_le.2 hT hx)
    (fun x hx => Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact hy) hx)

theorem FunctionFieldForm.mem_iff_mem_span_restrictSet (R : Subalgebra g.vE.integer K) {I : Set K} (hI : IsIdealDefinedOverForm L R I) (z : K) :
    z ∈ I ↔ z ∈ Submodule.span R (L.incl '' L.restrictSet I) := by
  constructor
  · intro hz; rw [hI] at hz; exact hz
  · intro hz; have : z ∈ L.extendIdeal R (L.restrictSet I) := hz; rw [← hI] at this; exact this

theorem FunctionFieldForm.hasIntegralRepresentation_preimage_mul_of_mul {X' : Set L.FormField} {z : K} {k : L.FormField} (hk : k ≠ 0) (h : L.HasIntegralRepresentation X' (z * L.incl k)) :
    L.HasIntegralRepresentation {t | t * k ∈ X'} z := by
  obtain ⟨n, c, t, h1, h2, he⟩ := h
  refine ⟨n, c, fun i => t i * k⁻¹, h1, fun i => ?_, ?_⟩
  · show t i * k⁻¹ * k ∈ X'
    rw [mul_assoc, inv_mul_cancel₀ hk, mul_one]; exact h2 i
  · have hk' : L.incl k ≠ 0 := (map_ne_zero _).2 hk
    have : z = z * L.incl k * L.incl k⁻¹ := by rw [map_inv₀]; field_simp
    rw [this, he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem FunctionFieldForm.isIdealDefinedOverForm_colon (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (R : Subalgebra g.vE.integer K) (hP : IsPointDefinedOverForm L R)
    {I : Set K} (hI : IsIdealDefinedOverForm L R I) (s : Finset L.FormField) :
    IsIdealDefinedOverForm L R (colon R I (L.extendIdeal R (s : Set L.FormField))) := by
  classical
  have hO : L.integerImage ⊆ L.restrictSubalgebra R := by
    rintro y ⟨x, _, hle, hy⟩
    show L.incl y ∈ R
    rw [hy]; exact R.algebraMap_mem (⟨x, hle⟩ : g.vE.integer)
  have hXI := L.isSubmoduleSet_restrictSet R hI
  have hIi := L.mem_iff_mem_span_restrictSet R hI
  have hI0 : (0 : K) ∈ I := (hIi 0).2 (Submodule.zero_mem _)
  have hIadd : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I := fun a ha b hb =>
    (hIi _).2 (Submodule.add_mem _ ((hIi a).1 ha) ((hIi b).1 hb))
  have hIsm : ∀ r ∈ R, ∀ a ∈ I, r * a ∈ I := fun r hr a ha => (hIi _).2 (by
    have := Submodule.smul_mem _ (⟨r, hr⟩ : R) ((hIi a).1 ha)
    simpa [Subalgebra.smul_def] using this)
  let Y : Finset L.FormField → Set L.FormField := fun T => {t | t ∈ L.restrictSubalgebra R ∧ ∀ k ∈ T, t * k ∈ L.restrictSet I}
  have hY : ∀ T, IsSubmoduleSet (L.restrictSubalgebra R) (Y T) := fun T =>
    ⟨⟨(L.restrictSubalgebra R).zero_mem, fun k _ => by rw [zero_mul]; exact hXI.1⟩,
     fun i hi j hj => ⟨(L.restrictSubalgebra R).add_mem hi.1 hj.1, fun k hk => by rw [add_mul]; exact hXI.2.1 _ (hi.2 k hk) _ (hj.2 k hk)⟩,
     fun u hu i hi => ⟨(L.restrictSubalgebra R).mul_mem hu hi.1, fun k hk => by rw [mul_assoc]; exact hXI.2.2 _ hu _ (hi.2 k hk)⟩⟩
  have hXk : ∀ k : L.FormField, IsSubmoduleSet (L.restrictSubalgebra R) {t | t * k ∈ L.restrictSet I} := fun k =>
    ⟨by show (0 : L.FormField) * k ∈ L.restrictSet I; rw [zero_mul]; exact hXI.1,
     fun i hi j hj => by show (i + j) * k ∈ L.restrictSet I; rw [add_mul]; exact hXI.2.1 _ hi _ hj,
     fun u hu i hi => by show u * i * k ∈ L.restrictSet I; rw [mul_assoc]; exact hXI.2.2 _ hu _ hi⟩
  have hYdn : Y s ⊆ L.restrictSet (colon R I (L.extendIdeal R (s : Set L.FormField))) := by
    intro t ⟨htR, hts⟩
    refine ⟨htR, fun j hj => ?_⟩
    have hj' : j ∈ Submodule.span R (L.incl '' (s : Set L.FormField)) := hj
    clear hj
    induction hj' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      have := hts k hk
      rw [← map_mul]; exact this
    | zero => rw [mul_zero]; exact hI0
    | add x y _ _ hx hy => rw [mul_add]; exact hIadd _ hx _ hy
    | smul r x _ hx =>
      show L.incl t * ((r : K) * x) ∈ I
      rw [mul_left_comm]; exact hIsm _ r.2 _ hx
  refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
  · have main : ∀ T : Finset L.FormField, T ⊆ s → ∃ B : K, B ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R) ∧ B ≠ 0 ∧ B⁻¹ ∈ R ∧ L.HasIntegralRepresentation (Y T) (x * B) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        have hx1 : x ∈ Submodule.span R (L.incl '' (L.restrictSubalgebra R : Set L.FormField)) := by
          have := Submodule.smul_mem (Submodule.span R (L.incl '' (L.restrictSubalgebra R : Set L.FormField))) (⟨x, hx.1⟩ : R)
            (Submodule.subset_span ⟨1, (L.restrictSubalgebra R).one_mem, map_one _⟩)
          simpa [Subalgebra.smul_def] using this
        obtain ⟨B, hB, hB0, hBi, h⟩ := L.exists_mul_hasIntegralRepresentation_of_mem_span R hP (X' := (L.restrictSubalgebra R : Set L.FormField))
          ⟨(L.restrictSubalgebra R).zero_mem, fun i hi j hj => (L.restrictSubalgebra R).add_mem hi hj, fun u hu i hi => (L.restrictSubalgebra R).mul_mem hu hi⟩ hx1
        exact ⟨B, hB, hB0, hBi, L.hasIntegralRepresentation_mono (Y' := Y ∅) (fun t ht => ⟨ht, fun k hk => absurd hk (Finset.notMem_empty k)⟩) h⟩
      | insert k T hkT ih =>
        intro hsub
        obtain ⟨B, hB, hB0, hBi, h⟩ := ih (fun a ha => hsub (Finset.mem_insert_of_mem ha))
        have hxk : x * L.incl k ∈ I := hx.2 _ (Submodule.subset_span ⟨k, hsub (Finset.mem_insert_self k T), rfl⟩)
        obtain ⟨b, hb, hb0, hbi, hk⟩ := L.exists_mul_hasIntegralRepresentation_of_mem_span R hP hXI ((hIi _).1 hxk)
        have h1 : L.HasIntegralRepresentation (Y T) (x * (B * b)) := by
          rw [← mul_assoc, mul_comm]; exact L.hasIntegralRepresentation_mul _ (hY T).2.2 h hb
        have h2 : L.HasIntegralRepresentation {t | t * k ∈ L.restrictSet I} (x * (B * b)) := by
          by_cases hk0 : k = 0
          · exact L.hasIntegralRepresentation_mono (fun t _ => by show t * k ∈ L.restrictSet I; rw [hk0, mul_zero]; exact hXI.1) h1
          · refine L.hasIntegralRepresentation_preimage_mul_of_mul hk0 ?_
            have : x * (B * b) * L.incl k = B * (x * L.incl k * b) := by ring
            rw [this]; exact L.hasIntegralRepresentation_mul _ hXI.2.2 hk hB
        have h3 := L.hasIntegralRepresentation_inter hS hL _ hO (hY T) (hXk k) h1 h2
        refine ⟨B * b, (L.baseChangeSubalgebra _).mul_mem hB hb, mul_ne_zero hB0 hb0, by rw [mul_inv]; exact R.mul_mem hBi hbi,
          L.hasIntegralRepresentation_mono (Y' := Y (insert k T)) (fun t ht => ?_) h3⟩
        obtain ⟨⟨htR, htT⟩, htk⟩ := ht
        refine ⟨htR, fun a ha => ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact htk
        · exact htT a ha
    obtain ⟨B, _, hB0, hBi, h⟩ := main s subset_rfl
    have k := L.mem_span_of_hasIntegralRepresentation R (L.hasIntegralRepresentation_mono hYdn h)
    have : x = B⁻¹ * (x * B) := by field_simp
    show x ∈ (Submodule.span R (L.incl '' L.restrictSet (colon R I (L.extendIdeal R (s : Set L.FormField)))) : Set K)
    rw [this]
    have := Submodule.smul_mem _ (⟨B⁻¹, hBi⟩ : R) k
    simpa [Subalgebra.smul_def] using this
  · have hx' : x ∈ Submodule.span R (L.incl '' L.restrictSet (colon R I (L.extendIdeal R (s : Set L.FormField)))) := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hy
    | zero => exact ⟨R.zero_mem, fun j _ => by rw [zero_mul]; exact hI0⟩
    | add x y _ _ hx hy =>
      exact ⟨R.add_mem hx.1 hy.1, fun j hj => by rw [add_mul]; exact hIadd _ (hx.2 j hj) _ (hy.2 j hj)⟩
    | smul r x _ hx =>
      refine ⟨show (r : K) * x ∈ R from R.mul_mem r.2 hx.1, fun j hj => ?_⟩
      show (r : K) * x * j ∈ I
      rw [mul_assoc]; exact hIsm _ r.2 _ (hx.2 j hj)
end

theorem idealFormStableAtVerticalPoint_of_integersSplit (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) : IdealFormStableAtVerticalPoint.{u} := by
  intro kk _ g K _ _ L R _ hP I J hI hJ
  refine ⟨L.isIdealDefinedOverForm_inter hS hL R hP hI hJ, L.isIdealDefinedOverForm_span_of_subset R ?_, L.isIdealDefinedOverForm_span_of_subset R ?_, ?_⟩
  · rintro x (hx | hx)
    · rw [hI] at hx
      refine Submodule.span_mono (Set.image_mono fun y hy => ?_) hx
      exact Submodule.subset_span (Or.inl hy)
    · rw [hJ] at hx
      refine Submodule.span_mono (Set.image_mono fun y hy => ?_) hx
      exact Submodule.subset_span (Or.inr hy)
  · rintro _ ⟨i, hi, j, hj, rfl⟩
    rw [hI] at hi
    rw [hJ] at hj
    have := Submodule.mul_mem_mul hi hj
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a * b, Submodule.subset_span ⟨L.incl a, ha, L.incl b, hb, by rw [map_mul]⟩, map_mul _ _ _⟩
  · rintro ⟨s, rfl⟩
    exact L.isIdealDefinedOverForm_colon hS hL R hP hI s

end Desingularization.SemistableReduction.LevelIdeals
