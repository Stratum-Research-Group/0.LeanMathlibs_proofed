import Desingularization.SemistableReduction.SncBlowups.MonomialIdealProperties
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.MonomialIdealBoundary
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.TaylorNormBounds
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.ClosureAndGluingProperties
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.CenterOnNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.PrincipalizingMonomialBlowup
import Desingularization.SemistableReduction.Patching.BoundsSameQIdeals
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding subset_of_isCoherentIdeal
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus hiding hasCoeffsIn_span_monomials_of_isLogTranslation isLogRegular_of_eq isTaylorCoeffIdeal_integralClosure_eq_of_isMonomialIdeal isMonomialIdeal_congr isMonomialIdeal_congr_boundary preservesCoeffs_of_isLogTranslation isTaylorCoeffIdeal_eq_of_isMonomialIdeal monomials_congr normalizedBlowup_top one_mem_monomials_pullback modelBoundsTaylorNorm_unitIdeal powIdeal_zero modelBoundsTaylorNorm_of_isPrincipalSubmodule isAdmissibleIdeal_of_subset modelBoundsTaylorNorm_trans exists_mem_monomials_idealNorm_eq
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.MonomialIdealNorm
universe u

theorem monomialIdealProperties_of_coeffPreservationProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (H : Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup.SemistableReductionHypotheses k) (hB : SubalgebraSpectrumProperties k)
    (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hM : NormalizedBlowupModelProperties k) (hK : CoeffPreservationProperties k) : MonomialIdealProperties k := by
  intro A
  have sm := H.sm _ _ A.F
  have pe : ∀ R ∈ A.space, Desingularization.LogRegularModels.pullback A.space A.F.π R = A.F.π R := fun R hR => hI.pull_self A.F.var A.F.idl hR
  have iclAt : ∀ V J, Desingularization.LogRegularModels.IsOpenSubspace V A.space → A.F.G.IsCoveredByInvariantCharts V → (∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.space A.F.π) R) → A.F.IsAdmissibleIdeal V J →
      ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) R := by
    intro V J hV iV gV qJ R hR mJ
    obtain ⟨MI, -, hMI, -⟩ := H.mm _ _ A.F A.space V (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) sm hV iV gV (hM.qops sm hV qJ qJ).2.2.2.1
    have e := eq_integralClosureIdeal_of_isMonomial H hB hIc hK (hV.1 hR) (gV R hR) (hMI R hR).1 (isMonomial_congr_boundary (pe R (hV.1 hR)).symm mJ)
      (Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup.subset_of_isCoherentIdeal iV qJ.1 hR)
    exact isMonomial_congr_boundary (pe R (hV.1 hR)) (isMonomial_congr_ideal e (hMI R hR).2)
  refine ⟨fun V J hV iV gV qJ mJ R hR => iclAt V J hV iV
      (fun R hR => good_congr_boundary (pe R (hV.1 hR)).symm (gV R hR)) qJ R hR (mJ R hR), ?_, ?_,
    fun R hR I J mI mJ => isMonomialIdeal_mul_add_pow (Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup.subset_of_isCoherentIdeal A.F.inv A.F.idl hR) mI mJ,
    fun J qJ R hR p => isMonomialIdeal_of_isPrincipalAt qJ hR p, fun R hR h1 => isRegularWithNormalCrossings_of_one_mem (A.F.reg R hR h1).some h1⟩
  · intro V V₀ J hV iV gV h0 i0 ne qJ mJ
    have gV' : ∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.space A.F.π) R := fun R hR => good_congr_boundary (pe R (hV.1 hR)).symm (gV R hR)
    have h0X : Desingularization.LogRegularModels.IsOpenSubspace V₀ A.space := ⟨h0.1.trans hV.1, h0.2⟩
    obtain ⟨qb, eb⟩ := H.cu _ _ A.F A.space V₀ J sm h0X ne i0 qJ
    obtain ⟨MI, qM, hMI, -⟩ := H.mm _ _ A.F A.space V (Desingularization.LogRegularModels.extendByClosure V₀ J) sm hV iV gV' (Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.MonomialIdealNorm.isAdmissibleIdeal_of_subset hV.1 qb)
    have vV : Desingularization.LogRegularModels.IsNormalVariety V := H.ov _ _ _ A.F.var hV (ne.mono h0.1)
    have on0 : ∀ R' ∈ V₀, MI R' = J R' := fun R' hR' => by
      have := eq_of_isMonomial H (hV.1 (h0.1 hR')) (gV' R' (h0.1 hR')) (hMI R' (h0.1 hR')).1
        (isMonomial_congr_ideal (eb R' hR').symm (isMonomial_congr_boundary (pe R' (hV.1 (h0.1 hR'))).symm (mJ R' hR')))
      rw [this, eb R' hR']
    intro R hR
    have e : MI R = Desingularization.LogRegularModels.extendByClosure V₀ J R := by
      refine Set.Subset.antisymm (fun f hf => ⟨Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup.subset_of_isCoherentIdeal iV qM.1 hR hf, fun R' hR' le => ?_⟩) (fun f hf => ?_)
      · rw [← on0 R' hR', hI.gen vV qM.1 hR (h0.1 hR') le]; exact Submodule.subset_span hf
      · obtain ⟨c, τ, t0, tay, e⟩ := (hMI R hR).1
        rw [e]; refine Submodule.subset_span ⟨f, hf, 0, ?_⟩
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, t0]
    exact isMonomial_congr_boundary (pe R (hV.1 hR)) (isMonomial_congr_ideal e (hMI R hR).2)
  · intro J qJ R hR gR mJ
    obtain ⟨oG, iG, -⟩ := H.go _ _ A.F A.space sm
    have g' : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.space A.F.π) R := good_congr_boundary (pe R hR).symm gR
    refine ⟨iclAt _ J oG iG (fun R h => h.2) (Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.MonomialIdealNorm.isAdmissibleIdeal_of_subset oG.1 qJ) R ⟨hR, g'⟩ mJ, fun R' hR' d => ?_⟩
    have mJ' := isMonomial_congr_boundary (pe R hR).symm mJ
    refine (H.ll _ _ A.F _ J R R' (isAdmissibleIdeal_top (F := A.F)) qJ (by rw [normalizedBlowup_one A.F H.nv]; exact hR) hR' d g'
      ⟨J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.space A.F.π) R, Set.inter_subset_right, ?_⟩).1
    rw [hI.pull_self A.F.var qJ.1 hR]; exact mJ'
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
