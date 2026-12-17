import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BlowupChartDescent
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem blowupCommutesWithDescent (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) (hB : BlowupChartDescends.{u}) : BlowupCommutesWithDescent.{u} := by
  intro kk _ g B K _ _ M X 𝔱 𝔰 hbO hbL hX hX' hV hXl hIl hVl hgen
  have hvO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties g.vE hbO (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties g.vE hbO)
  have hvL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties M.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties M.valuation hbL (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties M.valuation hbL)
  obtain ⟨s, -, hs, hXs⟩ := id hXl
  have hsub : ∀ A ∈ s, spec A ⊆ X := fun A hA =>
    hXs ▸ Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  have data : ∀ A ∈ s, ∃ T, IsLevelChartGeneratingIdeal M X 𝔱 A T := by
    intro A hA
    obtain ⟨T, hTf, hT, hTg⟩ := hIl A (hs A hA).1 (hs A hA).2 (hsub A hA)
    exact ⟨T, (hs A hA).1, (hs A hA).2, hsub A hA, hTf, hT, hTg⟩
  have hsubL : ∀ A ∈ s, spec (M.restrictSubalgebra A) ⊆ M.formSpace X := by
    intro A hA
    rw [spec_restrictSubalgebra_eq_image h4 h5 M (hs A hA).2]
    exact Set.image_mono (hsub A hA)
  ext S'
  constructor
  · intro hS'
    obtain ⟨S, hS, -, -, -, -, -, -, hdom⟩ := id hS'
    obtain ⟨R, hR, rfl⟩ := hS
    rw [hXs] at hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    obtain ⟨T, hG⟩ := data A hA
    have hAS' : M.restrictSubalgebra A ≤ S' :=
      (show M.restrictSubalgebra A ≤ M.restrictSubalgebra R from fun y hy => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRA hy).trans hdom.1
    obtain ⟨t, ht, ht0, hS't⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_le_iff_of_isGeneratedOn hbL hvL hX' (hsubL A hA)
      (⟨hG.2.2.2.2.1, hgen A T hG⟩ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn (M.restrictSubalgebra A) 𝔰 T)).1 ⟨hS', hAS'⟩
    obtain ⟨hCl, hCd⟩ := hB kk g B K M X 𝔱 hbO hbL hX hV hVl A T hG t ht ht0
    rw [← hCd, spec_restrictSubalgebra_eq_image h4 h5 M hCl] at hS't
    obtain ⟨R', hR', rfl⟩ := hS't
    exact ⟨R', (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hbO (hsub A hA) hG.2.2.2.2.2 ⟨t, ht, rfl⟩
      ((map_ne_zero M.incl).2 ht0) hR').1, rfl⟩
  · rintro ⟨R', hR', rfl⟩
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := id hR'
    rw [hXs] at hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    obtain ⟨T, hG⟩ := data A hA
    have hAR' : A ≤ R' := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRA).trans hdom.1
    have hTA : M.incl '' T ⊆ (A : Set K) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hG.2.2.2.2.1 hx
    obtain ⟨_, ⟨t, ht, rfl⟩, hσ0, hR't⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_le_iff_of_isGeneratedOn hbO hvO hX (hsub A hA)
      (⟨hTA, hG.2.2.2.2.2⟩ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A 𝔱 (M.incl '' T))).1 ⟨hR', hAR'⟩
    have ht0 : t ≠ 0 := fun h => hσ0 (by rw [h, map_zero])
    obtain ⟨hCl, hCd⟩ := hB kk g B K M X 𝔱 hbO hbL hX hV hVl A T hG t ht ht0
    have h9 := restrictSubalgebra_mem_spec h4 M hCl hR't
    rw [hCd] at h9
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hbL (hsubL A hA) (hgen A T hG) ht ht0 h9).1

end Desingularization.SemistableReduction.LevelIdeals
