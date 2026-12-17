import Desingularization.SemistableReduction.SeriesFamilies.StableIdealSheaf
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StrictStabilityInvariance
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableIdealMembership
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.IntegralClosureStability
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.MonomialIdealStability
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.InvariantPoints
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem stabilityProperties_of_chainFamilyProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k)
    (hA : CoeffSpanProperties k) (hC : ChainFamilyProperties k) (hM : NormalizedBlowupModelProperties k) (hCG : ClosureExtensionProperties k) : StabilityProperties k :=
  ⟨StrictStability.isStrictlyStable_iff_isStable_and_forall_isStrictlyStable k hT hIc, StrictStability.isStrictlyStable_integralClosureIdeal_and_radicalIdeal k hT hB hV hK hI hIc, StrictStability.inv_sInv_addI_mulI_powI k hK hI hIc,
    StrictStability.inv_pullback_of_over k hB hV hK hI hIc, StrictStability.sInv_closeUp k hB hV hC hCG, StrictStability.mem_of_le k hB,
    InvariantPoint.isInvariantPoint_iff_isStrictlyStable_closureIdeal k hB hV hI hC, InvariantPoint.isInvariantPoint_of_radical_eq_nonUnits k hB hV hI hIc hT hK hC,
    InvariantPoint.isStrictlyStable_complementIdeal_and_isCovered k hB hV hI hT hK hC, InvariantPoint.one_mem_of_isGenericTranslate k hB hV hI hIc hT,
    InvariantPoint.isPrincipalAt_of_isGenericTranslate k hV hI hK hC, StrictStability.isStrictlyStable_of_forall_isMonomialIdeal_pullback_boundary k hV hK hM hC⟩

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
