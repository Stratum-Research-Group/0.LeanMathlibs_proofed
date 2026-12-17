import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HasFormMonotone
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem exists_le_forall_mem_range_inclusion_of_directed (hd : ∀ (L : FunctionFieldFormOver g B K) (x : K), ∃ L' : FunctionFieldFormOver g B K, L ≤ L' ∧ ∃ y : L'.FormField, L'.incl y = x)
    (T : Finset K) (L : FunctionFieldFormOver g B K) :
    ∃ L' : FunctionFieldFormOver g B K, L ≤ L' ∧ ∀ x ∈ T, ∃ y : L'.FormField, L'.incl y = x := by
  classical
  refine Finset.induction_on T ⟨L, le_rfl, by simp⟩ ?_
  intro a T _ ih
  obtain ⟨L₁, hL₁, hT⟩ := ih
  obtain ⟨L₂, hL₂, y, hy⟩ := hd L₁ a
  refine ⟨L₂, hL₁.trans hL₂, fun x hx => ?_⟩
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ⟨y, hy⟩
  · obtain ⟨z, hz⟩ := hT x hx
    have hr : L₁.incl.fieldRange ≤ L₂.incl.fieldRange :=
      (Prod.mk_le_mk.1 (show (L₁.E, L₁.incl.fieldRange) ≤ (L₂.E, L₂.incl.fieldRange) from hL₂)).2
    obtain ⟨w, hw⟩ := RingHom.mem_fieldRange.1 (hr (RingHom.mem_fieldRange.2 ⟨z, hz⟩))
    exact ⟨w, hw⟩

private theorem exists_finset_image_inclusion_eq (L : FunctionFieldFormOver g B K) (t : Finset K) (h : ∀ x ∈ t, ∃ y : L.FormField, L.incl y = x) :
    ∃ s : Finset L.FormField, L.incl '' (s : Set L.FormField) = (t : Set K) := by
  classical
  choose! f hf using h
  refine ⟨t.image f, ?_⟩
  ext z
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hf x hx]; exact hx
  · intro hz
    exact ⟨f z, ⟨z, hz, rfl⟩, hf z hz⟩

theorem eventuallyLarge_nonempty_formModel_of_levelChartProperties (hd : ∀ (L : FunctionFieldFormOver g B K) (x : K), ∃ L' : FunctionFieldFormOver g B K, L ≤ L' ∧ ∃ y : L'.FormField, L'.incl y = x)
    (h0 : ∀ L L' : FunctionFieldFormOver g B K, L ≤ L' → ∀ A : Subalgebra g.vE.integer K, IsChartDefinedOverForm L A → IsChartDefinedOverForm L' A)
    (hF : ∀ L : FunctionFieldFormOver g B K, LevelChartProperties L)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hne : Nonempty (FunctionFieldFormOver g B K)) :
    EventuallyLarge fun L : FunctionFieldFormOver g B K => Nonempty (FormModel L X) := by
  classical
  obtain ⟨s0, hs0f, -, hs0c, hX0⟩ := hX.1
  choose! tA htA using fun A (hA : A ∈ s0) => (hs0c A hA).1
  obtain ⟨L₀, -, hT⟩ := exists_le_forall_mem_range_inclusion_of_directed hd (hs0f.toFinset.biUnion tA) hne.some
  have hch0 : ∀ A ∈ s0, IsChartDefinedOverForm L₀ A := by
    intro A hA
    obtain ⟨s, hs⟩ := exists_finset_image_inclusion_eq L₀ (tA A) fun x hx =>
      hT x (Finset.mem_biUnion.2 ⟨A, hs0f.mem_toFinset.2 hA, hx⟩)
    have hAe : A = Algebra.adjoin g.vE.integer (L₀.incl '' (s : Set L₀.FormField)) := by rw [hs, htA A hA]
    rw [hAe]
    exact ((hF L₀).l1 s).1
  exact ⟨L₀, fun L hL => nonempty_formModel_of_levelChartProperties L (hF L) X hX
    ⟨s0, hs0f, fun A hA => ⟨hs0c A hA, h0 L₀ L hL A (hch0 A hA)⟩, hX0⟩⟩

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem eventuallyLarge_nonempty_formModel (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hne : Nonempty (FunctionFieldForm g K)) :
    EventuallyLarge fun L : FunctionFieldForm g K => Nonempty (FormModel L X) :=
  eventuallyLarge_nonempty_formModel_of_levelChartProperties (fieldFormsDirected kk g K).2.1 (fun L L' h => (hasFormMonotone kk g K L L' h).1) levelChartProperties_functionFieldForm X hX hne

end

end Desingularization.SemistableReduction.LevelIdeals
