import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.CompositumSubfield
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SmallLevelDescent
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem existsLevelFormAboveSmallForm : ExistsLevelFormAboveSmallForm.{u} := by
  intro kk _ g K _ _ F
  obtain ⟨M, hM⟩ := SubfieldCompositum.exists_discreteSubfield_ge F.toDiscreteSubfieldOver
  obtain ⟨N, hN, hNr⟩ := SubfieldCompositum.exists_functionFieldFormOver_fieldRange_eq_compositum F M hM
  refine ⟨N, ?_, ?_⟩
  · rw [hN]; exact hM
  · rw [hNr]
    rintro _ ⟨y, rfl⟩
    exact SubfieldCompositum.inclusion_mem_compositum F M.E y

theorem smallFormsUnderDirected : SmallFormsUnderDirected.{u} := by
  intro kk _ g K _ _ L F F' hF hF'
  classical
  obtain ⟨s, hs⟩ := F.fin
  obtain ⟨s', hs'⟩ := F'.fin
  obtain ⟨sK, hK⟩ := F'.fg
  have hx : ∀ x : F'.FormField, ∃ t : Finset g.Eb, (∀ a ∈ t, a ∈ L.E) ∧
      ∀ E'' : Subfield g.Eb, (∀ a ∈ t, a ∈ E'') → F'.incl x ∈ SubfieldCompositum.compositum F E'' := by
    intro x
    obtain ⟨y, hy⟩ := hF'.2 ⟨x, rfl⟩
    exact SubfieldCompositum.exists_finset_mem_compositum_of_mem F L.E _ (hy ▸ SubfieldCompositum.inclusion_mem_compositum_subfield_of_formLE F L hF y)
  choose t ht ht' using hx
  obtain ⟨M, hML, hSM, -⟩ := SubfieldCompositum.exists_discreteSubfield_le_with_uniformizer_eq L.toDiscreteSubfieldOver (g.le₀.trans L.le) (s ∪ s' ∪ sK.biUnion t) (by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · rcases Finset.mem_union.1 ha with ha | ha
      · exact hF.1 (SubfieldCompositum.mem_subfield_of_eq_closure F.toDiscreteSubfieldOver s hs a ha)
      · exact hF'.1 (SubfieldCompositum.mem_subfield_of_eq_closure F'.toDiscreteSubfieldOver s' hs' a ha)
    · obtain ⟨x, -, hax⟩ := Finset.mem_biUnion.1 ha
      exact ht x a hax)
  have hFieldLe : F.E ≤ M.E := SubfieldCompositum.subfield_le_of_base_le_of_generators_mem F.toDiscreteSubfieldOver s hs M.E M.le fun a ha =>
    hSM a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  have hF'M : F'.E ≤ M.E := SubfieldCompositum.subfield_le_of_base_le_of_generators_mem F'.toDiscreteSubfieldOver s' hs' M.E M.le fun a ha =>
    hSM a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  obtain ⟨N, hN, hNr⟩ := SubfieldCompositum.exists_functionFieldFormOver_fieldRange_eq_compositum F M hFieldLe
  have hNE : N.E = M.E := by rw [hN]
  refine ⟨N, (SubfieldCompositum.le_iff_subfield_le_and_fieldRange_le F N).2 ⟨hNE ▸ hFieldLe, ?_⟩, (SubfieldCompositum.le_iff_subfield_le_and_fieldRange_le F' N).2 ⟨hNE ▸ hF'M, ?_⟩, hNE ▸ hML, ?_⟩
  · rw [hNr]
    rintro _ ⟨y, rfl⟩
    exact SubfieldCompositum.inclusion_mem_compositum F M.E y
  · rw [hNr]
    exact SubfieldCompositum.fieldRange_le_of_generators_mem F' _ sK hK (fun c hc => SubfieldCompositum.algebraMap_mem_compositum F M.E c (hF'M hc)) fun x hx =>
      ht' x M.E fun a ha => hSM a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, ha⟩))
  · rw [hNr]
    exact SubfieldCompositum.compositum_le_fieldRange F L hF M.E hML

theorem existsCommonSmallLevelUnder : ExistsCommonSmallLevelUnder.{u} := by
  intro kk _ g h K _ _ L₀ L F₂ hlev hU
  classical
  choose s hs using fun i => (F₂ i).fin
  have hLE : ∀ i, (L i).E = L₀.E := fun i => by rw [← hlev i]
  obtain ⟨M, hML, hSM, hϖ⟩ := SubfieldCompositum.exists_discreteSubfield_le_with_uniformizer_eq L₀ (g.le₀.trans L₀.le) (Finset.univ.biUnion s) (by
    intro a ha
    obtain ⟨i, -, hai⟩ := Finset.mem_biUnion.1 ha
    rw [← hLE i]
    exact (hU i).1 (SubfieldCompositum.mem_subfield_of_eq_closure (F₂ i).toDiscreteSubfieldOver (s i) (hs i) a hai))
  have hFieldLe : ∀ i, (F₂ i).E ≤ M.E := fun i => SubfieldCompositum.subfield_le_of_base_le_of_generators_mem (F₂ i).toDiscreteSubfieldOver (s i) (hs i) M.E M.le fun a ha =>
    hSM a (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩)
  choose N hN hNr using fun i => SubfieldCompositum.exists_functionFieldFormOver_fieldRange_eq_compositum (F₂ i) M (hFieldLe i)
  have hNE : ∀ i, (N i).E = M.E := fun i => by rw [hN i]
  refine ⟨M, N, fun i => (SubfieldCompositum.le_iff_subfield_le_and_fieldRange_le (F₂ i) (N i)).2 ⟨(hNE i) ▸ hFieldLe i, ?_⟩, hN, fun i => ⟨?_, ?_⟩, hϖ⟩
  · rw [hNr i]
    rintro _ ⟨y, rfl⟩
    exact SubfieldCompositum.inclusion_mem_compositum (F₂ i) M.E y
  · rw [hNE i, hLE i]; exact hML
  · rw [hNr i]
    exact SubfieldCompositum.compositum_le_fieldRange (F₂ i) (L i) (hU i) M.E (by rw [hLE i]; exact hML)

end Desingularization.SemistableReduction.LevelIdeals
