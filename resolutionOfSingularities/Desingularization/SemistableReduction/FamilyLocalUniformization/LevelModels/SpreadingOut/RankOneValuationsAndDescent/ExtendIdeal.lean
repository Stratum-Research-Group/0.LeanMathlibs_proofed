import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealLevelForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheafPullback
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace IdealExtension

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def extendIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K := fun R => L.spanImage R (𝔍 (L.comapSubalgebra R))

theorem exists_finite_generators_on_affineChart {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    ∃ (A : Subalgebra g.vE.integer K) (T : Set L.formField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ T.Finite ∧
      T ⊆ (L.comapSubalgebra A : Set L.formField) ∧ (∃ f ∈ T, f ≠ 0) ∧
      ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, 𝔍 (L.comapSubalgebra R') = Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R') T := by
  obtain ⟨cs, -, hcs, hX⟩ := s.cov
  have hR' := hR
  rw [hX] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by
    rw [hX]
    exact fun Q hQ => Set.mem_iUnion₂.2 ⟨A, hA, hQ⟩
  obtain ⟨A', hA'c, hA'𝒳, hiff⟩ := s.chart A (hcs A hA).1 hAX (hcs A hA).2
  obtain ⟨T, hTf, hTA', hne, hT⟩ := h𝔍 A' hA'c hA'𝒳
  refine ⟨A, T, (hcs A hA).1, hRA, hTf, fun t ht => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.le_comapSubalgebra_of_mem_iff_exists_div hiff (hTA' ht), hne, ?_⟩
  rintro R' ⟨p, hp, rfl⟩
  exact hT _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.comapSubalgebra_localizationAt_mem_spec (hcs A hA).2 hiff hp)

theorem isCoherentIdealSheaf_extendIdeal {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.extendIdeal L 𝔍) := by
  apply Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isCoherentIdealSheaf_of_locally_finitely_generated (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_grading g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g)
  intro R hR
  obtain ⟨A, T, hA, hRA, hTf, hTA, ⟨f, hf, hf0⟩, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.exists_finite_generators_on_affineChart s h𝔍 hR
  refine ⟨A, L.incl '' T, hA, hRA, hTf.image _, ⟨?_, fun R' hR' => ?_⟩, L.incl f, ⟨f, hf, rfl⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hTA ht
  · show L.spanImage R' (𝔍 (L.comapSubalgebra R')) = _
    rw [hT R' hR', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanImage_spanIn]
  · exact fun h => hf0 ((map_eq_zero_iff _ L.incl.injective).1 h)

theorem spanIn_eq_self_and_subset {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) {S : Subalgebra kk L.formField} (hS : S ∈ s.𝒳) :
    Desingularization.LogRegularModels.spanIn S (𝔍 S) = 𝔍 S ∧ 𝔍 S ⊆ S := by
  obtain ⟨⟨cs, -, -, hch, h𝒳⟩, -⟩ := s.var
  have hS' := hS
  rw [h𝒳] at hS'
  obtain ⟨A, hA, hSA⟩ := Set.mem_iUnion₂.1 hS'
  have hA𝒳 : Desingularization.LogRegularModels.spec A ⊆ s.𝒳 := by
    rw [h𝒳]
    exact fun Q hQ => Set.mem_iUnion₂.2 ⟨A, hA, hQ⟩
  obtain ⟨T, -, hTA, -, hT⟩ := h𝔍 A (hch A hA) hA𝒳
  have hAS : A ≤ S := ((Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk).spec_iff.1 hSA).2.1
  rw [hT S hSA, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_spanIn_eq]
  exact ⟨rfl, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_subset fun t ht => hAS (hTA ht)⟩

theorem exists_formUniformizer_pow_mem {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hc : Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal) {S : Subalgebra kk L.formField} (hS : S ∈ s.𝒳) :
    ∃ n : ℕ, L.formUniformizer ^ n ∈ 𝔍 S := by
  obtain ⟨-, n, hn⟩ := hc S hS (show L.formUniformizer ∈ L.uniformizerIdeal S from Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem rfl)
  rw [(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.spanIn_eq_self_and_subset s h𝔍 hS).1] at hn
  exact ⟨n, hn⟩

theorem eq_self_of_isUnitIn_formUniformizer {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hc : Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal) {S : Subalgebra kk L.formField} (hS : S ∈ s.𝒳)
    (hU : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer) : 𝔍 S = S := by
  obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.exists_formUniformizer_pow_mem s h𝔍 hc hS
  obtain ⟨h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.spanIn_eq_self_and_subset s h𝔍 hS
  rw [← h1]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_eq_of_isUnitIn_mem h2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_pow hU n) (by rw [h1]; exact hn)

end IdealExtension
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
