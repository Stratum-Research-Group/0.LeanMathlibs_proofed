import Desingularization.SemistableReduction.Patching.MonomialBlowupStep
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.CenterOnNormalizedBlowup
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
namespace Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.GermFamilies
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Submodule
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem subset_integralClosureIdeal (R : Subalgebra k K) (I : Set K) : I ⊆ Desingularization.LogRegularModels.integralClosureIdeal R I := fun f hf =>
  ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => by
    by_cases h : i = 1
    · subst h; simpa using subset_span hf
    · simp [h], by simp⟩

end Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
