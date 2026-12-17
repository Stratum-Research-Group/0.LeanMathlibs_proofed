import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.UniformizerPowValuation
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_mem_subfield (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscreteSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L : FunctionFieldForm g K) (c : g.Eb) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ c ∈ L'.E := by
  obtain ⟨L₁, h1, hc⟩ := DiscreteSubfield.exists_subfield_le_and_mem L.toDiscreteSubfieldOver c
  obtain ⟨L₂, h2, h3⟩ := hext L L₁ h1
  exact ⟨L₂, h3, by rw [h2]; exact hc⟩

theorem exists_le_forall_mem_subfield (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscreteSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L : FunctionFieldForm g K) (s : Finset g.Eb) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ c ∈ s, c ∈ L'.E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, ha⟩ := exists_le_mem_subfield hext L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact h12.1 (h1 x hx)

theorem exists_le_inclusion_eq (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscreteSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L : FunctionFieldForm g K) (x : K) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∃ y : L'.FormField, L'.incl y = x := by
  classical
  obtain ⟨n, c, f, rfl⟩ := L.gen x
  obtain ⟨L', hLL, hc⟩ := exists_le_forall_mem_subfield hext L (Finset.univ.image c)
  refine ⟨L', hLL, RingHom.mem_fieldRange.mp ?_⟩
  refine sum_mem fun i _ => mul_mem ?_ (hLL.2 (RingHom.mem_fieldRange.mpr ⟨f i, rfl⟩))
  obtain ⟨y, hy⟩ := L'.exists_inclusion_eq_algebraMap_of_mem_subfield (c i) (hc _ (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩

theorem exists_le_forall_mem_fieldRange (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscreteSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L : FunctionFieldForm g K) (s : Finset K) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ s, x ∈ L'.incl.fieldRange := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, y, hy⟩ := exists_le_inclusion_eq hext L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    · exact h12.2 (h1 x hx)

theorem exists_le_and_le (hext : ∀ (L : FunctionFieldForm g K) (L' : DiscreteSubfield g), L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'')
    (L L' : FunctionFieldForm g K) : ∃ L'' : FunctionFieldForm g K, L ≤ L'' ∧ L' ≤ L'' := by
  classical
  obtain ⟨s, hs⟩ := L'.fin
  obtain ⟨t, ht⟩ := L'.fg
  obtain ⟨L₁, h1, hs1⟩ := exists_le_forall_mem_subfield hext L s
  obtain ⟨L₂, h2, ht2⟩ := exists_le_forall_mem_fieldRange hext L₁ (t.image L'.incl)
  have hE : L'.E ≤ L₂.E := by
    rw [hs]
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | hx)
    · exact L₂.le hx
    · exact h2.1 (hs1 x hx)
  refine ⟨L₂, h1.trans h2, hE, ?_⟩
  · show L'.incl.fieldRange ≤ L₂.incl.fieldRange
    let S : IntermediateField L'.E L'.FormField :=
      { (L₂.incl.fieldRange.comap L'.incl) with
        algebraMap_mem' := fun c => by
          show L'.incl (algebraMap L'.E L'.FormField c) ∈ L₂.incl.fieldRange
          rw [L'.compat]
          exact RingHom.mem_fieldRange.mpr ⟨algebraMap L₂.E L₂.FormField ⟨c, hE c.2⟩, L₂.compat _⟩ }
    have hS : IntermediateField.adjoin L'.E (t : Set L'.FormField) ≤ S := by
      refine IntermediateField.adjoin_le_iff.mpr fun y hy => ?_
      show L'.incl y ∈ L₂.incl.fieldRange
      exact ht2 _ (Finset.mem_image_of_mem _ hy)
    rw [ht] at hS
    intro x hx
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact hS (IntermediateField.mem_top : y ∈ (⊤ : IntermediateField L'.E L'.FormField))

end

theorem fieldFormsDirected_of_exists_extend
    (hext : ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (L' : DiscreteSubfield g),
      L.E ≤ L'.E → ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'') : FieldFormsDirected.{u} := by
  intro kk _ g K _ _
  exact ⟨exists_le_and_le (hext kk g K), exists_le_inclusion_eq (hext kk g K), exists_le_mem_subfield (hext kk g K)⟩

end Desingularization.SemistableReduction.LevelIdeals
