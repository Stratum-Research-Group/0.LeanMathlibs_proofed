import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealFormOfSpecialFiberCosupport
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheafPullback
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace IdealSheafExtension

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def extendIdealSheaf (L : FunctionFieldForm g K) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K := fun R => L.extendIdeal R (𝔍 (L.restrictSubalgebra R))

theorem exists_isAffineChart_finite_generators {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    ∃ (A : Subalgebra g.vE.integer K) (T : Set L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ T.Finite ∧
      T ⊆ (L.restrictSubalgebra A : Set L.FormField) ∧ (∃ f ∈ T, f ≠ 0) ∧
      ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, 𝔍 (L.restrictSubalgebra R') = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R') T := by
  obtain ⟨cs, -, hcs, hX⟩ := s.cov
  have hR' := hR
  rw [hX] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by
    rw [hX]
    exact fun Q hQ => Set.mem_iUnion₂.2 ⟨A, hA, hQ⟩
  obtain ⟨hA'c, hA'𝒳⟩ := s.chart A (hcs A hA).1 hAX (hcs A hA).2
  obtain ⟨T, hTf, hTA', hne, hT⟩ := h𝔍 _ hA'c hA'𝒳
  refine ⟨A, T, (hcs A hA).1, hRA, hTf, hTA', hne, ?_⟩
  rintro R' ⟨p, hp, rfl⟩
  exact hT _ (LevelIdeal.restrictSubalgebra_localizationAt_mem_spec (hcs A hA).2 hp)

theorem isCoherentIdealSheaf_extendIdealSheaf (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X (extendIdealSheaf L 𝔍) := by
  have hG := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties g.vE hB
  apply Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isCoherentIdealSheaf_of_locally_finitely_generated hB hG (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties g.vE hB hG)
  intro R hR
  obtain ⟨A, T, hA, hRA, hTf, hTA, ⟨f, hf, hf0⟩, hT⟩ := exists_isAffineChart_finite_generators s h𝔍 hR
  refine ⟨A, L.incl '' T, hA, hRA, hTf.image _, ⟨?_, fun R' hR' => ?_⟩, L.incl f, ⟨f, hf, rfl⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hTA ht
  · show L.extendIdeal R' (𝔍 (L.restrictSubalgebra R')) = _
    rw [hT R' hR', LevelIdeal.extendIdeal_span]
  · exact fun h => hf0 ((map_eq_zero_iff _ L.incl.injective).1 h)

theorem span_apply_eq_and_apply_subset {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ s.𝒳) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (𝔍 S) = 𝔍 S ∧ 𝔍 S ⊆ S := by
  obtain ⟨⟨cs, -, -, hch, h𝒳⟩, -⟩ := s.var
  have hS' := hS
  rw [h𝒳] at hS'
  obtain ⟨A, hA, hSA⟩ := Set.mem_iUnion₂.1 hS'
  have hA𝒳 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ s.𝒳 := by
    rw [h𝒳]
    exact fun Q hQ => Set.mem_iUnion₂.2 ⟨A, hA, hQ⟩
  obtain ⟨T, -, hTA, -, hT⟩ := h𝔍 A (hch A hA) hA𝒳
  have hAS : A ≤ S := ((LevelIdeal.specLocalization_valuation L).spec_iff.1 hSA).2.1
  rw [hT S hSA, LevelIdeal.span_span]
  exact ⟨rfl, LevelIdeal.span_subset_of_subset fun t ht => hAS (hTA ht)⟩

theorem exists_uniformizerForm_pow_mem {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ s.𝒳) :
    ∃ n : ℕ, L.uniformizerForm ^ n ∈ 𝔍 S := by
  obtain ⟨-, n, hn⟩ := hc S hS (show L.uniformizerForm ∈ L.uniformizerIdeal S from LevelIdeal.mem_span_of_mem rfl)
  rw [(span_apply_eq_and_apply_subset s h𝔍 hS).1] at hn
  exact ⟨n, hn⟩

theorem apply_eq_self_of_isUnitIn_uniformizerForm {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ s.𝒳)
    (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm) : 𝔍 S = S := by
  obtain ⟨n, hn⟩ := exists_uniformizerForm_pow_mem s h𝔍 hc hS
  obtain ⟨h1, h2⟩ := span_apply_eq_and_apply_subset s h𝔍 hS
  rw [← h1]
  exact LevelIdeal.span_eq_of_isUnitIn_mem h2 (LevelIdeal.isUnitIn_pow hU n) (by rw [h1]; exact hn)

end IdealSheafExtension
end Desingularization.SemistableReduction.LevelIdeals
