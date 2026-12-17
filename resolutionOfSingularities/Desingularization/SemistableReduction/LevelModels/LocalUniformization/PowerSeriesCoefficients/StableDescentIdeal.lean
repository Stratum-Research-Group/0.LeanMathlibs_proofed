import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DescentIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsStableDescentIdeal_of_descentIdealIsCoherent (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hCG : ExtendByClosureProperties vk) (hQU : QuotientOfWallLiesOverOpen vk)
    (h1 : DescentIdeals.DescentIdealIsCoherent vk) (h2 : DescentIdeals.PresentationsPreserveDescentIdeal vk) (h3 : DescentIdeals.DescentIdealCosupported vk) (h4 : DescentIdeals.QuotientMemBlowupOfDescentIdeal vk) : ExistsStableDescentIdeal vk := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨hs, hUo, hq⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hrI := h1 A B i μ N M a b Ξ hc hM ha hb hΞ
  refine ⟨DescentIdeals.descentIdeal A B i μ M a b Ξ, ⟨hrI, h2 A B i μ N M a b Ξ hc hM ha hb hΞ⟩,
    h3 A B i μ N M a b Ξ hc hM ha hb hΞ, ?_⟩
  intro R' hR'
  obtain ⟨R₀, hR₀, hdom⟩ := hq R' hR'
  have hXv : IsSeparatedVariety A.variety := A.F.var
  have hsI : IsCoherentIdealSheaf A.variety (wallQuotientIdeal A N M a b) := hs.1.1
  have hWv : IsSeparatedVariety (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)) := (hN.var hXv hsI).1
  have hUv : IsSeparatedVariety (wallQuotientOpen A N M a b) := hV.openVar A.K _ _ hWv hUo ⟨R₀, hR₀⟩
  obtain ⟨hJ, hJeq, -⟩ := hCG hWv hUv hrI
  have hUU : IsOpenSubspace (wallQuotientOpen A N M a b) (wallQuotientOpen A N M a b) := ⟨subset_rfl, fun R hR => hUo.2 R hR⟩
  have hsp := (hI.at_pt hUU hrI hR₀).2.1
  obtain ⟨s, hsm, hs0, hspec⟩ := h4 A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' R₀ hR₀ hdom
  have hJR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (wallQuotientOpen A N M a b) (DescentIdeals.descentIdeal A B i μ M a b Ξ) R₀ =
      span R₀ (DescentIdeals.descentIdeal A B i μ M a b Ξ R₀) := by rw [hJeq R₀ hR₀, hsp]
  exact ((hN.at_pt hWv hJ (hUo.1 hR₀) hJR).mpr ⟨s, hsm, hs0, hspec⟩).1

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
