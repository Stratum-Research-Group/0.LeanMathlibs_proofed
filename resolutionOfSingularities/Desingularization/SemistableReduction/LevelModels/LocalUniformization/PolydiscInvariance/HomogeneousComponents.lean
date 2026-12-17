import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.StableIdealHomogeneousComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem stableBlowupOrdersMonomials_of_monomialIsQuotient (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hMonomialIsQuotient : BallFamilies.MonomialIsQuotientOfStableIdeals vk) : StableBlowupOrdersMonomials vk := by
  intro A B i ι _ v N hc s y S hs hy hS
  classical
  obtain ⟨I, hI, hIz⟩ := StableIdealHomogeneousComponents.exists_isStableIdeal_isPrincipalAt_div_mem L Fm C hMonomialIsQuotient hc hs hy S hS (S ×ˢ S)
    (fun q hq => Finset.mem_product.1 hq)
  refine ⟨I, hI, fun y' hy' hB hd => ?_⟩
  obtain ⟨⟨T, hT, hTf, -, e⟩, hpr⟩ := hIz y' hy' hB hd
  exact ⟨⟨T, hT, hTf, e⟩, fun hp f hf g hg => hpr hp (f, g) (Finset.mem_product.2 ⟨hf, hg⟩)⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
