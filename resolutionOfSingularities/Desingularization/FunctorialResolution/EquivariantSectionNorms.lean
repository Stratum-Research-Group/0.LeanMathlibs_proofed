import Desingularization.FunctorialResolution.EquivariantChartValuations.ChartTransitions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.EquivariantChartValuations

theorem equivariant_section_norm_bounds : ChartActionPreservesHeight.{u} := by
  unfold ChartActionPreservesHeight
  intro k K _ _ _ r L ρ α F ι _ A Λ _ ci cj h T J hρ hcov hA hX hJ hTA hαT hspan κ _ _ hκ w y ev z hTi _ _ hev hz
  have hcoh : LogRegularModels.IsCoherentIdeal F.X J := hJ.1
  have hne : ∀ i, ({a : A i | (a : K) ∈ globalSections J (A i)} : Set (A i)).Nonempty := fun i =>
    ⟨0, by simpa using zero_mem_sections hcoh (hA i).1 (hA i).2⟩
  unfold setNorm
  apply le_antisymm
  · exact sSup_norm_image_le z (hne (cj w)) fun f hf =>
      norm_le_sSup_sections_of_chart_transition hcov hspan w y ev z hev hz f hf
  · exact sSup_norm_image_le y (hne (ci w)) fun a ha =>
      norm_le_sSup_sections_of_chart_transition_symm F hρ hcov hA hcoh hspan w y ev z hev hz a ha

end Desingularization.FunctorialResolution
