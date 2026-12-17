import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationUniformizerPower
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_form_mem_subfield (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L : FunctionFieldForm g K) (c : g.Eb) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ c ∈ L'.E := by
  obtain ⟨L₁, h1, hc⟩ := L.toDiscretelyValuedSubfield.exists_subfield_le_and_mem c
  obtain ⟨L₂, h2, h3⟩ := hext L L₁ h1
  exact ⟨L₂, h3, by rw [h2]; exact hc⟩

theorem exists_le_form_finset_subset_subfield (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L : FunctionFieldForm g K) (s : Finset g.Eb) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ c ∈ s, c ∈ L'.E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, ha⟩ := exists_le_form_mem_subfield hext L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact h12.1 (h1 x hx)

theorem exists_le_form_embedding_eq (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L : FunctionFieldForm g K) (x : K) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∃ y : L'.formField, L'.incl y = x := by
  classical
  obtain ⟨n, c, f, rfl⟩ := L.gen x
  obtain ⟨L', hLL, hc⟩ := exists_le_form_finset_subset_subfield hext L (Finset.univ.image c)
  refine ⟨L', hLL, RingHom.mem_fieldRange.mp ?_⟩
  refine sum_mem fun i _ => mul_mem ?_ (hLL.2 (RingHom.mem_fieldRange.mpr ⟨f i, rfl⟩))
  obtain ⟨y, hy⟩ := L'.base (c i) (hc _ (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩

theorem exists_le_form_finset_subset_fieldRange (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L : FunctionFieldForm g K) (s : Finset K) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ s, x ∈ L'.incl.fieldRange := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, y, hy⟩ := exists_le_form_embedding_eq hext L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    · exact h12.2 (h1 x hx)

theorem exists_le_le_form (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L L' : FunctionFieldForm g K) : ∃ L'' : FunctionFieldForm g K, L ≤ L'' ∧ L' ≤ L'' := by
  classical
  obtain ⟨s, hs⟩ := L'.fin
  obtain ⟨t, ht⟩ := L'.fg
  obtain ⟨L₁, h1, hs1⟩ := exists_le_form_finset_subset_subfield hext L s
  obtain ⟨L₂, h2, ht2⟩ := exists_le_form_finset_subset_fieldRange hext L₁ (t.image L'.incl)
  refine ⟨L₂, h1.trans h2, ?_, ?_⟩
  · show L'.E ≤ L₂.E
    rw [hs]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x (hx | hx)
    · exact L₂.le hx
    · exact h2.1 (hs1 x hx)
  · show L'.incl.fieldRange ≤ L₂.incl.fieldRange
    let S : IntermediateField kk L'.formField :=
      { (L₂.incl.fieldRange.comap L'.incl) with
        algebraMap_mem' := fun c => by
          show L'.incl (algebraMap kk L'.formField c) ∈ L₂.incl.fieldRange
          rw [L'.compat, ← L₂.compat]
          exact RingHom.mem_fieldRange.mpr ⟨_, rfl⟩ }
    have hS : IntermediateField.adjoin kk (t : Set L'.formField) ≤ S := by
      refine IntermediateField.adjoin_le_iff.mpr fun y hy => ?_
      show L'.incl y ∈ L₂.incl.fieldRange
      exact ht2 _ (Finset.mem_image_of_mem _ hy)
    rw [ht] at hS
    intro x hx
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact hS (IntermediateField.mem_top : y ∈ (⊤ : IntermediateField kk L'.formField))

end

theorem formsDirected_of_exists_extension
    (hext : ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g),
      L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'') : FormsDirected.{u} := by
  intro kk _ g K _ _
  exact ⟨exists_le_le_form (hext kk g K), exists_le_form_embedding_eq (hext kk g K), exists_le_form_mem_subfield (hext kk g K)⟩

end Desingularization.SemistableReduction.LevelSubrings
