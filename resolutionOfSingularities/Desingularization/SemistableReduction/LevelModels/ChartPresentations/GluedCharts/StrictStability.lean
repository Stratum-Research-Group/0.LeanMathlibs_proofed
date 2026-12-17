import Desingularization.SemistableReduction.SncBlowups.StrictStability
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.StableIdeal
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.StrictlyStableOperations
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses MonomialIdealStrictlyStable IsStableUnderIdealOps
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties hiding mem_presentationsAt_of_le exists_eq_presentation_of_mem_presentationsAt integralClosureIdeal_eq_of_isPrincipalAt isInvariantIdeal_of_isStrictlyStable isLocalSubalgebra_of_mem isPoint_of_mem preservesCoeffs_torus_or_presentationsAt preservesCoeffs_of_mem_presentationsAt mem_integralClosureIdeal_of_mem mem_radical_of_mem one_mem_spanIn_of_inv_mem one_mem_boundaryIdeal_top isOpenSubspace_self isStrictlyStable_closureIdeal_of_preservesCoeffs isStrictlyStable_integralClosureIdeal_radicalIdeal isStrictlyStable_of_isStable_of_integrallyClosed isStrictlyStable_mul_add_pow isStrictlyStable_boundaryIdeal isStable_closureIdeal_of_isStrictlyStable isStable_of_isStrictlyStable preservesCoeffs_torus_of_isStable
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties
universe u

theorem strictStabilityProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) (hM : NormalizedBlowupModelProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (hStableIntClosureExt : PresentationChain.StableIntegralClosureAndExtension k) : StrictStabilityProperties k := by
  intro A
  refine ⟨fun J hJ hc hs => isStableIdeal_of_isStrictlyStable hI hIc hT A hJ hc hs,
    fun J h => Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties.isStrictlyStable_integralClosureIdeal_radicalIdeal hB hV hI hIc hM hK hT hStableIntClosureExt A J h,
    fun J hJ => isStrictlyStable_of_isStableIdeal hT A hJ.1 fun R hR => (Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties.integralClosureIdeal_eq_of_isPrincipalAt hB hV hIc A hR (hJ.2 R hR)).subset,
    fun R hR p hp => preservesCoeffs_of_torus_or_mem_presAt hB hV hK hT A R hR p hp,
    fun I J hI' hJ' => isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A I J hI' hJ',
    fun r E hE R hR p hp => preservesCoeffs_spanIn hK p.τ (preservesCoeffs_of_torus_or_mem_presAt hB hV hK hT A R hR p hp)
      (preservesCoeffs_iUnion fun i => hE i R hR p hp),
    fun ξ hξ hN => isStrictlyStable_closureIdeal hB hV hK hT A ξ hξ hN,
    fun ξ hξ J hJ hsub hrad => isStrictlyStable_closureIdeal hB hV hK hT A ξ hξ fun p hp => ?_,
    fun ξ hξ hs hπ => isStableIdeal_closureIdeal hV hI hIc hT A ξ hξ hs hπ,
    fun J hJ hs => ⟨Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties.isInvariantIdeal_of_isStrictlyStable hT A hJ hs, fun M => ?_⟩⟩
  · rw [← hrad]
    exact hK.krad p.τ (preservesCoeffs_of_torus_or_mem_presAt hB hV hK hT A ξ hξ p hp) hsub
      fun f hf d => Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties.mem_radical_of_mem (hsub (hJ ξ hξ p hp f hf d)) (hJ ξ hξ p hp f hf d)
  · have hP := (hI.ops A.F.idl A.F.idl).2.2.1 M
    have hπs := Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties.isStrictlyStable_boundaryIdeal hB hV hI hIc hT A
    refine isStableIdeal_of_isStrictlyStable hI hIc hT A (hI.ops hJ hP).2.1 ?_
      (isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A J _ hs ((isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A _ _ hπs hπs).2.2 M)).2.1
    intro R hR f hf
    have hfR : f ∈ R := (hI.at_pt (Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StrictStabilityProperties.isOpenSubspace_self hV A.F.var) A.F.idl hR).1 hf
    exact ⟨hfR, M, Submodule.subset_span (Submodule.subset_span
      (Or.inr (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M)))⟩

end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
