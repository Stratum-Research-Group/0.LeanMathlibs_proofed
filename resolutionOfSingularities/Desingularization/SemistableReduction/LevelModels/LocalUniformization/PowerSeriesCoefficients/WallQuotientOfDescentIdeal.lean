import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallQuotient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem wallQuotient_of_stableDescentIdeal (hExtUp : StrictlyStableIdealExtends vk) (hWP : PullbackPrincipalOnWall vk) (hU : QuotientOfWallLiesOverOpen vk) (hR : ExistsStableDescentIdeal vk) (hWallIsBlowupOfPullback : WallIsBlowupOfPullback vk) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallQuotient vk := by
  intro A B i μ N M a b Ξ hC hM ha hb hΞ
  by_cases hE : (wall A B i μ M a b Ξ).Nonempty
  · obtain ⟨hs0, hUo, hUw⟩ := hU A B i μ N M a b Ξ hC hM ha hb hΞ
    obtain ⟨R1, hR1⟩ := hE
    obtain ⟨R₀, hR₀, -⟩ := hUw R1 hR1
    obtain ⟨r₀, hSI, hCo, hW⟩ := hR A B i μ N M a b Ξ hC hM ha hb hΞ
    obtain ⟨I, d, hI, hIn, -⟩ :=
      hExtUp A (wallQuotientIdeal A N M a b) (wallQuotientOpen A N M a b) r₀ hs0 hUo ⟨R₀, hR₀⟩ hSI hCo
    have hdown : ∀ R' ∈ wall A B i μ M a b Ξ,
        R'.comap (i.restrictScalars vk.integer) ∈ normalizedBlowup A.variety I := by
      intro R' hR'
      rw [hIn]
      exact hW R' hR'
    refine ⟨I, hI, ?_⟩
    intro R' hR' hOW
    have hw : R' ∈ wall A B i μ M a b Ξ := ⟨hR', hOW⟩
    obtain ⟨f, g, -, -, -, -, -, hfa, hgb⟩ := hWP A B i μ N M a b Ξ hC hM ha hb hΞ R' hw
    exact ⟨hdown R' hw, ⟨f, hfa⟩, ⟨g, hgb⟩,
      hWallIsBlowupOfPullback A B i μ N M a b Ξ hC hM ha hb hΞ I hI hdown R' hw⟩
  · refine ⟨a, ha, ?_⟩
    intro R' hR' hOW
    exact absurd ⟨R', hR', hOW⟩ hE

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
