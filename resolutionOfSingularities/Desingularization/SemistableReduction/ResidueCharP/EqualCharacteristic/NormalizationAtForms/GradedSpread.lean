import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationAtForms.GenericFiberEtaleChartCover
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem eventually_isLogChartPoint_of_isUnitIn {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) (hπ : ∀ R ∈ F.X, F.π R = groundConstantIdealOnBase g K R) (L₀ : FunctionFieldForm g K) :
    ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L → ∀ sp : FormModel L F.X, ∀ S ∈ sp.𝒳, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → IsLogChartPoint L sp.𝒳 S := by
  obtain ⟨n, B, c, d, y, W, hB, hsubB, hcov⟩ := exists_genericFiberEtaleChart_cover_not_isVertical F (NormalizedBlowupCharts.specLocalization_rankOneBase g) (logChartNearGoodPoint_of_rankOneBase g) hπ
  obtain ⟨L₁, h01, h1⟩ := exists_le_forall_fin_of_eventually n (fun k (L : FunctionFieldForm g K) => ∃ T : Finset L.FormField,
      B k = Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.FormField)) ∧ IsLogChart L (Algebra.adjoin L.valuation.integer (T : Set L.FormField)) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (B k), L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Algebra.adjoin L.valuation.integer (T : Set L.FormField)))
    (fun k L₀ => eventually_adjoin_isLogChart_of_genericFiberEtaleChart (B k) (c k) (d k) (y k) (W k) (hB k) L₀) L₀
  refine ⟨L₁, h01, fun L hL sp S hS hU => ?_⟩
  obtain ⟨R, hR, rfl⟩ := sp.loc S hS
  obtain ⟨k, hk⟩ := hcov R hR (not_isVertical_of_isUnitIn_uniformizerForm L hU)
  obtain ⟨T, hBT, hlg, hpts⟩ := h1 L hL k
  have hl := adjoinHasForm kk g K L T
  rw [← hBT] at hl
  have hch := sp.chart (B k) (hB k).ch (hsubB k) hl.1
  rw [hl.2] at hch
  exact ⟨_, hlg, hpts R hk, hch.2⟩

theorem exists_formModel_torusGrading_of_chart_cover {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) (L : FunctionFieldForm g K) (sp : FormModel L F.X)
    (s : Set (Subalgebra g.vE.integer K)) (hne : s.Nonempty)
    (hsch : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hcov : F.X = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (T : Subalgebra g.vE.integer K → Finset L.FormField)
    (hT : ∀ A ∈ s, A = Algebra.adjoin g.vE.integer (L.incl '' (T A : Set L.FormField)))
    (hTh : ∀ A ∈ s, ∀ x ∈ T A, ∃ l, L.incl x ∈ F.G.pc l)
    (hH : ∀ S ∈ sp.𝒳, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → IsLogChartPoint L sp.𝒳 S) :
    ∃ (s : FormModel L F.X) (G' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading L.valuation L.FormField j),
      G'.IsCoveredByHomogeneousCharts s.𝒳 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 L.groundConstantIdeal ∧ G'.IsHomogeneousIdeal s.𝒳 L.groundConstantIdeal ∧
      (∀ l x, x ∈ G'.pc l ↔ L.incl x ∈ F.G.pc l) ∧
      ∀ S ∈ s.𝒳, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → IsLogChartPoint L s.𝒳 S := by
  classical
  have hsub : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ F.X := fun A hA => by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  have hl1 : ∀ A ∈ s, IsChartDefinedOverForm L A ∧ L.restrictSubalgebra A = Algebra.adjoin L.valuation.integer (T A : Set L.FormField) := by
    intro A hA
    have h := adjoinHasForm kk g K L (T A)
    rw [← hT A hA] at h
    exact h
  have hch : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) ⊆ sp.𝒳 := fun A hA =>
    sp.chart A (hsch A hA) (hsub A hA) (hl1 A hA).1
  have hhom : ∀ A ∈ s, ∀ x ∈ (T A : Set L.FormField), ∃ l, x ∈ L.gradedComponent F.G l := fun A hA x hx => hTh A hA x hx
  obtain ⟨A₀, hA₀⟩ := hne
  have hfr : ∀ x : L.FormField, ∃ a ∈ ⨆ l, L.gradedComponent F.G l, ∃ b ∈ ⨆ l, L.gradedComponent F.G l, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := (hch A₀ hA₀).1.2.1 x
    rw [(hl1 A₀ hA₀).2] at ha hb
    exact ⟨a, mem_iSup_gradedComponent_of_mem_adjoin L F.G _ (hhom A₀ hA₀) ha, b, mem_iSup_gradedComponent_of_mem_adjoin L F.G _ (hhom A₀ hA₀) hb, hb0, hx⟩
  have hpc0 : L.groundConstantForm ∈ L.gradedComponent F.G 0 := algebraMap_mem_gradedComponent_zero L F.G L.groundConstant
  refine ⟨sp, L.restrictGrading F.G hfr, ?_, ?_, ?_, fun _ _ => Iff.rfl, hH⟩
  · intro S hS
    obtain ⟨R, hR, rfl⟩ := sp.loc S hS
    rw [hcov] at hR
    obtain ⟨A, hA, p, hp, rfl⟩ := Set.mem_iUnion₂.1 hR
    refine ⟨L.restrictSubalgebra A, (hch A hA).1, ?_, ⟨p.comap (L.restrictSubalgebraHom A), Ideal.comap_isPrime _ _, FormsOverSubfield.formOfLocalizationEqOverSubfield kk g g.E₀ K L A p hp (hl1 A hA).1⟩,
      (hch A hA).2⟩
    rw [(hl1 A hA).2]
    exact isHomogeneousSubalgebra_adjoin _ _ (hhom A hA)
  · intro A _ _
    exact ⟨{L.groundConstantForm}, Set.finite_singleton _, Set.singleton_subset_iff.2 (groundConstantForm_mem_subalgebra L A), ⟨L.groundConstantForm, rfl, functionFieldForm_groundConstantForm_ne_zero L⟩,
      fun _ _ => rfl⟩
  · intro A _ _ _
    refine ⟨{L.groundConstantForm}, Set.singleton_subset_iff.2 (groundConstantForm_mem_subalgebra L A), fun f hf => ⟨0, ?_⟩, fun _ _ => rfl⟩
    rw [Set.mem_singleton_iff.1 hf]; exact hpc0
end

private theorem exists_le_forall_mem_range_inclusion {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L₀ : FunctionFieldForm g K) (s : Finset K) :
    ∃ L : FunctionFieldForm g K, L₀ ≤ L ∧ ∀ x ∈ s, ∃ y : L.FormField, L.incl y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L₀, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, y, hy⟩ := (fieldFormsDirected kk g K).2.1 L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · obtain ⟨y₁, hy₁⟩ := h1 x hx
      have hr : x ∈ L₂.incl.fieldRange := h12.2 (RingHom.mem_fieldRange.mpr ⟨y₁, hy₁⟩)
      exact RingHom.mem_fieldRange.mp hr

theorem eventuallyExistsGradedSpread : EventuallyExistsGradedSpread.{u} := by
  classical
  intro kk _ _ g K _ _ j F hπ hne
  obtain ⟨L₀⟩ := hne
  obtain ⟨s, hfin, hs, hcov⟩ := (NormalizedBlowupCharts.varietyProperties_rankOneBase g).inv_cover F.var F.inv
  have hsne : s.Nonempty := by
    have h := (NormalizedBlowupCharts.varietyProperties_rankOneBase g).top F.var
    rw [hcov] at h
    obtain ⟨A, hA, -⟩ := Set.mem_iUnion₂.1 h
    exact ⟨A, hA⟩
  have hgen : ∀ A : Subalgebra g.vE.integer K, ∃ T : Finset K, A ∈ s →
      ((∀ f ∈ T, ∃ l, f ∈ F.G.pc l) ∧ A = Algebra.adjoin g.vE.integer (T : Set K)) := by
    intro A
    by_cases hA : A ∈ s
    · obtain ⟨T, hTf, hTh, hTA⟩ := (NormalizedBlowupCharts.grading_rankOneBase g).gens (hs A hA).2 (hs A hA).1.1
      exact ⟨hTf.toFinset, fun _ => ⟨fun f hf => hTh f (hTf.mem_toFinset.1 hf), by rw [hTf.coe_toFinset]; exact hTA⟩⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose T hT using hgen
  obtain ⟨L₁, _, hL₁⟩ := exists_le_forall_mem_range_inclusion L₀ (hfin.toFinset.biUnion T)
  obtain ⟨L₂, _, hL₂⟩ := eventually_isLogChartPoint_of_isUnitIn F hπ L₀
  obtain ⟨L₄, hL₄⟩ := eventuallyLarge_nonempty_formModel F.X F.var ⟨L₀⟩
  obtain ⟨L₅, h15, h25⟩ := (fieldFormsDirected kk g K).1 L₁ L₂
  obtain ⟨L₃, h53, h43⟩ := (fieldFormsDirected kk g K).1 L₅ L₄
  refine ⟨L₃, fun L hL => ?_⟩
  have h1L : L₁ ≤ L := le_trans (le_trans h15 h53) hL
  obtain ⟨sp⟩ := hL₄ L (le_trans h43 hL)
  have hpre : ∀ x : K, ∃ y : L.FormField, x ∈ hfin.toFinset.biUnion T → L.incl y = x := by
    intro x
    by_cases hx : x ∈ hfin.toFinset.biUnion T
    · obtain ⟨y₁, hy₁⟩ := hL₁ x hx
      have h2 : x ∈ L.incl.fieldRange := h1L.2 (RingHom.mem_fieldRange.2 ⟨y₁, hy₁⟩)
      obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 h2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose pre hpre using hpre
  have hmem : ∀ A ∈ s, ∀ x ∈ T A, L.incl (pre x) = x := fun A hA x hx =>
    hpre x (Finset.mem_biUnion.2 ⟨A, hfin.mem_toFinset.2 hA, hx⟩)
  refine exists_formModel_torusGrading_of_chart_cover F L sp s hsne (fun A hA => (hs A hA).1) hcov (fun A => (T A).image pre) ?_ ?_
    (hL₂ L (le_trans (le_trans h25 h53) hL) sp)
  · intro A hA
    have himg : L.incl '' (((T A).image pre : Finset L.FormField) : Set L.FormField) = (T A : Set K) := by
      rw [Finset.coe_image, Set.image_image]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        show L.incl (pre y) ∈ _
        rw [hmem A hA y hy]; exact hy
      · intro hx
        exact ⟨x, hx, hmem A hA x hx⟩
    rw [himg]
    exact (hT A hA).2
  · intro A hA x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [hmem A hA y hy]
    exact (hT A hA).1 y hy

end Desingularization.SemistableReduction.LevelIdeals
