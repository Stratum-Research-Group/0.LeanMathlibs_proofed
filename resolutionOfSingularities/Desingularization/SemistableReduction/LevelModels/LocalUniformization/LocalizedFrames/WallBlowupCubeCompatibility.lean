import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.TubeLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WallBlowupPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem wallBlowupCompatibleWithCube_of_wallBlowupTubeDescription (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk) : WallBlowupCompatibleWithCube vk := by
  intro A B i T N s V H a b c M e C c₀ c₁ hR σ hσ
  obtain ⟨σ', hσ', hc⟩ := exists_isStableIdeal_isCenterOnModel_iff Fm hR (isStableIdeal_of_appendsBallFamily hR.app hσ)
  refine ⟨σ', hσ', fun u hu => ⟨hc u hu, hasLogCoordinatesAtCenter_congr (hc u hu) (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h), ?_, ?_⟩⟩
  · intro σ₂ h₂ hpe σ₂' h₂' hc₂
    exact eqv_of_isCenterOnModel_iff L Fm Cc hR (isStableIdeal_of_appendsBallFamily hR.app hσ) hσ' hu (hc u hu) h₂ hpe h₂' hc₂
  · intro hg
    have hg' := (hasLogCoordinatesAtCenter_congr (hc u hu) (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h)).1 hg
    obtain ⟨z, hz, hcz, -, ps, pa, pb, -⟩ := exists_center_principal_pullbackIdeal L Fm Cc h4 hR hu
    have st := hR.rad.st
    exact ⟨see_of_principal_pullback L Fm Cc h4 hR hσ' hu (hc u hu) hg' hz hcz (isStableIdeal_pullbackIdeal Fm hR.set.cube st.1) ps,
      see_of_principal_pullback L Fm Cc h4 hR hσ' hu (hc u hu) hg' hz hcz (isStableIdeal_pullbackIdeal Fm hR.set.cube st.2.2.1) pa,
      see_of_principal_pullback L Fm Cc h4 hR hσ' hu (hc u hu) hg' hz hcz (isStableIdeal_pullbackIdeal Fm hR.set.cube st.2.2.2.1) pb,
      fun hT => boundsIdealAt_of_val_eq_one L Fm Cc h4 hR hσ hσ' hu (hc u hu) hg hT,
      maxTaylorCoeffNorm_pred_eq_supNormOnBall L Fm Cc h4 hR hσ hσ' hu (hc u hu) hg⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
