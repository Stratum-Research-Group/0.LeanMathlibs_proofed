import Desingularization.SemistableReduction.SeriesFamilies.IdealOperationStability
import Desingularization.SemistableReduction.SeriesFamilies.IntegralClosureCoeffs
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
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
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainLifts
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies hiding PresentationChainWordProperties ChainLiftsToBlowupOpen IsEquivariant ExtendStrictlyStableIdeal GaussPointGenerizationProperties GoodLocusInvariant IsStable IsInvariantPoint CodimLEOfDominatingModel ChainLiftsToEquivariant BlowupLifts.mulIdeal_eq BlowupLifts.isStableUnderIdealOps IsMember
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u

section
open scoped Pointwise
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulI_eq_span_mul_span (I J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  show Desingularization.LogRegularModels.spanIn R _ = _
  unfold Desingularization.LogRegularModels.spanIn
  congr 2
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

end

variable (k : Type u) [Field k]

theorem stableUnderAddMulPow_of_chainFamilyProperties (hChF : ChainFamilyProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hKeep : CoeffPreservationProperties k) (hIcl : IntegralClosureProperties k) (hCoherentIdeal : CoherentIdealProperties k) :
    SemistableCenters.PrincipalizingMonomialBlowup.StableUnderAddMulPow k := by
  intro K _ _ j F c
  have hX := hModel.self F
  have hXX := isOpenIn_self hVar F.var
  have hkeep : ∀ R ∈ F.X, ∀ m ∈ c.M, ∀ p ∈ m.presAt R, PreservesCoeffs p.τ R := fun R hR m hm p hp =>
    (hChF.mapsCoeffsInto_of_isMember c F.var F.inv hR (Or.inr ⟨m, hm, hp⟩)).1
  refine ⟨⟨hX.2, fun m hm R hR p hp f hf => ?_⟩, fun I J hI hJ => ?_⟩
  · have := c.πst m hm R hR p hp
    rw [hCoherentIdeal.pull_self F.var F.idl hR] at this
    exact this f hf
  have hq := hModel.qops hX.1 hXX hI.1 hJ.1
  have hCoeffsI : ∀ m ∈ c.M, ∀ R ∈ F.X, ∀ p ∈ m.presAt R, CoeffsInIntegralClosure R p.τ (Submodule.span R (I R)) :=
    fun m hm R hR p hp => coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) (hI.2 m hm R hR p hp)
  have hPJ : ∀ m ∈ c.M, ∀ R ∈ F.X, ∀ p ∈ m.presAt R, CoeffsInIntegralClosure R p.τ (Submodule.span R (J R)) :=
    fun m hm R hR p hp => coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) (hJ.2 m hm R hR p hp)
  refine ⟨⟨hq.2.1, fun m hm R hR p hp f hf => ?_⟩, ⟨hq.1, fun m hm R hR p hp f hf => ?_⟩,
    fun n => ⟨hq.2.2.1 n, fun m hm R hR p hp f hf => ?_⟩⟩
  · refine coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) ?_ f hf
    have hsub : ∀ S : Set K, S ⊆ I R ∪ J R → Desingularization.LogRegularModels.integralClosureIdeal R S ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (I R ∪ J R) := fun S hS =>
      hIcl.mono le_rfl (fun x hx => hIcl.span.2.2.1 (Submodule.subset_span (hS hx)))
    rintro g (hg | hg) d
    · exact hsub _ Set.subset_union_left (hI.2 m hm R hR p hp g hg d)
    · exact hsub _ Set.subset_union_right (hJ.2 m hm R hR p hp g hg d)
  · rw [mulI_eq_span_mul_span] at hf ⊢
    exact coeffsInIntegralClosure_mul hIcl hKeep (hkeep R hR m hm p hp) (hCoeffsI m hm R hR p hp) (hPJ m hm R hR p hp) f hf
  · exact coeffsInIntegralClosure_pow hIcl hKeep (hkeep R hR m hm p hp) (hCoeffsI m hm R hR p hp) n f hf

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainLifts
