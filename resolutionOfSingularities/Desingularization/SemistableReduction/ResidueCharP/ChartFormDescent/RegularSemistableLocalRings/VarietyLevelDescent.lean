import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SmallLevelDescent
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.SmallLevelForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def FormIsUnionOfFiniteLevelForms : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (F₁ : FunctionFieldFormOverFracField g K),
    FormLE F₁ L → ∀ y : L.FormField, ∃ F : FunctionFieldFormOverFracField g K, F₁ ≤ F ∧ FormLE F L ∧ ∃ z : F.FormField, F.incl z = L.incl y

theorem exists_finite_subset_mem_adjoin_of_mem {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {T : Set S} {x : S}
    (hx : x ∈ Algebra.adjoin R T) : ∃ U : Set S, U ⊆ T ∧ U.Finite ∧ x ∈ Algebra.adjoin R U := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨{x}, Set.singleton_subset_iff.2 hx, Set.finite_singleton x, Algebra.subset_adjoin rfl⟩
  | algebraMap r => exact ⟨∅, Set.empty_subset T, Set.finite_empty, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨U, hU, hUf, hxU⟩ := hx
    obtain ⟨V, hV, hVf, hyV⟩ := hy
    exact ⟨U ∪ V, Set.union_subset hU hV, hUf.union hVf,
      add_mem (Algebra.adjoin_mono Set.subset_union_left hxU) (Algebra.adjoin_mono Set.subset_union_right hyV)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨U, hU, hUf, hxU⟩ := hx
    obtain ⟨V, hV, hVf, hyV⟩ := hy
    exact ⟨U ∪ V, Set.union_subset hU hV, hUf.union hVf,
      mul_mem (Algebra.adjoin_mono Set.subset_union_left hxU) (Algebra.adjoin_mono Set.subset_union_right hyV)⟩

theorem exists_finite_subset_adjoin_eq_of_fg {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {T : Set S}
    (h : (Algebra.adjoin R T).FG) : ∃ U : Set S, U ⊆ T ∧ U.Finite ∧ Algebra.adjoin R T = Algebra.adjoin R U := by
  obtain ⟨t, ht⟩ := h
  have hm : ∀ x ∈ (t : Set S), ∃ U : Set S, U ⊆ T ∧ U.Finite ∧ x ∈ Algebra.adjoin R U := fun x hx =>
    exists_finite_subset_mem_adjoin_of_mem (ht ▸ Algebra.subset_adjoin hx)
  choose! U hUT hUf hxU using hm
  refine ⟨⋃ x ∈ (t : Set S), U x, Set.iUnion₂_subset hUT, t.finite_toSet.biUnion hUf, le_antisymm ?_ ?_⟩
  · rw [← ht]
    refine Algebra.adjoin_le fun x hx => ?_
    exact Algebra.adjoin_mono (Set.subset_biUnion_of_mem (u := U) hx) (hxU x hx)
  · exact Algebra.adjoin_mono (Set.iUnion₂_subset hUT)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_finite_generators_of_isChartDefinedOverForm {B : Subfield g.Eb} {M : FunctionFieldFormOver g B K} {A : Subalgebra g.vE.integer K} (hfg : A.FG) (hA : IsChartDefinedOverForm M A) :
    ∃ T : Set K, T.Finite ∧ (∀ x ∈ T, ∃ y : M.FormField, M.incl y = x) ∧ A = Algebra.adjoin g.vE.integer T := by
  have e : A = Algebra.adjoin g.vE.integer (M.incl '' (M.restrictSubalgebra A : Set M.FormField)) := hA
  obtain ⟨U, hU, hUf, hUe⟩ := exists_finite_subset_adjoin_eq_of_fg (e ▸ hfg)
  refine ⟨U, hUf, fun x hx => ?_, e.trans hUe⟩
  obtain ⟨y, -, hy⟩ := hU hx
  exact ⟨y, hy⟩

theorem isChartDefinedOverForm_adjoin_of_finite (h1 : AdjoinHasFormOverSubfield.{u}) {B : Subfield g.Eb} (M : FunctionFieldFormOver g B K) {T : Set K} (hT : T.Finite)
    (hM : ∀ x ∈ T, ∃ y : M.FormField, M.incl y = x) : IsChartDefinedOverForm M (Algebra.adjoin g.vE.integer T) := by
  classical
  have hr : T ⊆ Set.range M.incl := fun x hx => hM x hx
  have hf : (M.incl ⁻¹' T).Finite := hT.preimage M.incl.injective.injOn
  have e : M.incl '' ((hf.toFinset : Finset M.FormField) : Set M.FormField) = T := by
    rw [hf.coe_toFinset, Set.image_preimage_eq_of_subset hr]
  have h := (h1 kk g B K M hf.toFinset).1
  rwa [e] at h

theorem eventually_subset_range_of_finite (hd : SmallFormsUnderDirected.{u}) (hu : FormIsUnionOfFiniteLevelForms.{u}) {L : FunctionFieldForm g K} {F₁ : FunctionFieldFormOverFracField g K} (hF₁ : FormLE F₁ L)
    {Y : Set K} (hY : Y.Finite) (hL : ∀ x ∈ Y, ∃ y : L.FormField, L.incl y = x) :
    EventuallyAmongSmallFormsUnder L F₁ fun F => ∀ x ∈ Y, ∃ z : F.FormField, F.incl z = x := by
  refine EventuallyAmongSmallFormsUnder.forall_mem_of_finite hd hF₁ hY (P := fun x F => ∃ z : F.FormField, F.incl z = x) fun x hx => ?_
  obtain ⟨y, rfl⟩ := hL x hx
  obtain ⟨F₂, h1, h2, z, hz⟩ := hu kk g K L F₁ hF₁ y
  refine ⟨F₂, h1, h2, fun F hF _ _ => ?_⟩
  exact RingHom.mem_fieldRange.1 (hF.2 (RingHom.mem_fieldRange.2 ⟨z, hz⟩))

end

theorem varietyLevelDescends_of_directed_of_union (hd : SmallFormsUnderDirected.{u}) (hu : FormIsUnionOfFiniteLevelForms.{u}) (h1 : AdjoinHasFormOverSubfield.{u}) : VarietyLevelDescends.{u} := by
  intro kk _ g K _ _ L F₁ X hF₁ _ hX
  obtain ⟨s, hs, hA, hXs⟩ := hX
  have hg : ∀ A ∈ s, ∃ T : Set K, T.Finite ∧ (∀ x ∈ T, ∃ y : L.FormField, L.incl y = x) ∧ A = Algebra.adjoin g.vE.integer T :=
    fun A hAs => exists_finite_generators_of_isChartDefinedOverForm (hA A hAs).1.1 (hA A hAs).2
  choose! T hTf hTL hTe using hg
  obtain ⟨F₂, h2, h3, h4⟩ := eventually_subset_range_of_finite hd hu hF₁ (Y := ⋃ A ∈ s, T A) (hs.biUnion hTf) (fun x hx => by
    obtain ⟨A, hAs, hxA⟩ := Set.mem_iUnion₂.1 hx
    exact hTL A hAs x hxA)
  refine ⟨F₂, h2, h3, fun F hF hFL hϖ => ⟨s, hs, fun A hAs => ⟨(hA A hAs).1, ?_⟩, hXs⟩⟩
  have h := isChartDefinedOverForm_adjoin_of_finite h1 F (hTf A hAs) fun x hx => h4 F hF hFL hϖ x (Set.mem_iUnion₂.2 ⟨A, hAs, hx⟩)
  rwa [← hTe A hAs] at h

theorem formIsUnionOfFiniteLevelForms : FormIsUnionOfFiniteLevelForms.{u} := by
  intro kk _ g K _ _ L F₁ hF₁ y
  classical
  obtain ⟨s, hs⟩ := F₁.fin
  obtain ⟨t, ht, ht'⟩ := SubfieldCompositum.exists_finset_mem_compositum_of_mem F₁ L.E _ (SubfieldCompositum.inclusion_mem_compositum_subfield_of_formLE F₁ L hF₁ y)
  obtain ⟨M, hML, hSM, -⟩ := SubfieldCompositum.exists_discreteSubfield_le_with_uniformizer_eq L.toDiscreteSubfieldOver (g.le₀.trans L.le) (s ∪ t) (by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hF₁.1 (SubfieldCompositum.mem_subfield_of_eq_closure F₁.toDiscreteSubfieldOver s hs a ha)
    · exact ht a ha)
  have hFieldLe : F₁.E ≤ M.E := SubfieldCompositum.subfield_le_of_base_le_of_generators_mem F₁.toDiscreteSubfieldOver s hs M.E M.le fun a ha => hSM a (Finset.mem_union_left _ ha)
  obtain ⟨N, hN, hNr⟩ := SubfieldCompositum.exists_functionFieldFormOver_fieldRange_eq_compositum F₁ M hFieldLe
  have hNE : N.E = M.E := by rw [hN]
  refine ⟨N, (SubfieldCompositum.le_iff_subfield_le_and_fieldRange_le F₁ N).2 ⟨hNE ▸ hFieldLe, ?_⟩, ⟨hNE ▸ hML, ?_⟩, ?_⟩
  · rw [hNr]
    rintro _ ⟨z, rfl⟩
    exact SubfieldCompositum.inclusion_mem_compositum F₁ M.E z
  · rw [hNr]
    exact SubfieldCompositum.compositum_le_fieldRange F₁ L hF₁ M.E hML
  · have h : L.incl y ∈ N.incl.fieldRange := by
      rw [hNr]; exact ht' M.E fun a ha => hSM a (Finset.mem_union_right _ ha)
    exact RingHom.mem_fieldRange.1 h

theorem varietyLevelDescends_of_adjoinHasFormOverSubfield (h1 : AdjoinHasFormOverSubfield.{u}) : VarietyLevelDescends.{u} := varietyLevelDescends_of_directed_of_union smallFormsUnderDirected formIsUnionOfFiniteLevelForms h1

end Desingularization.SemistableReduction.LevelIdeals
