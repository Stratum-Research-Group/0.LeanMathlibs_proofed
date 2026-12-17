import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.OpenSubspaceSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem monomialIdealStrictlyStable (hChF : ChainProperties vk) (hModel : ModelProperties vk) (hVar : VarietyProperties vk) (hKeep : CoeffPreservationProperties vk) :
    ValuationSpaceFamilies.StableBlowupConditions.MonomialIdealStrictlyStable vk := by
  intro K _ _ j F W c V J _ hW hVW hmono m hm R hR p hp f hf
  have hRW : R ∈ W := hVW.1 hR
  have hWv := hModel.var hW
  have hWW : IsOpenSubspace W W := isOpenSubspace_self hVar hWv.1
  have hmem : IsMember c R p := Or.inr ⟨m, hm, hp⟩
  have hpiF := (hChF.pi c hW hWW hWv.2.1).2 R hRW p hmem
  have hkeep := (hChF.mapsCoeffsInto_of_isMember c hWv.1 hWv.2.1 hRW hmem).1
  have hJ := hmono R hR
  rw [hJ] at hf ⊢
  refine hKeep.kspan p.τ hkeep ?_ f hf
  intro g hg
  obtain ⟨u, hu, -, hτ⟩ := hpiF.2 g hg.2
  intro d
  rw [hτ, MvPowerSeries.coeff_C_mul, mul_comm]
  exact mul_mem_span (hu d) (subset_span hg)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
