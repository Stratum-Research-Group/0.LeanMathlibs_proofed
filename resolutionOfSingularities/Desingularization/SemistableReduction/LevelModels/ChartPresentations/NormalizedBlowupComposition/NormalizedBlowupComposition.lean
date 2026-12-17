import Desingularization.SemistableReduction.LogChartAlgebra.BlowupCompositionStability
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.NormalizedBlowupComposition.StablePullbackPower
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.CenterOnNormalizedBlowup
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
namespace Desingularization.SemistableReduction.BlowupFamilies.NormalizedBlowupComposition
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra hiding BlowupOfBlowup.isStable_of_pull_eq_mulIdeal_powIdeal blowupCompositionStable
open Desingularization.SemistableReduction.BlowupFamilies.NormalizedBlowupComposition
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable IsNormalizedBlowupCenterChart IsUniqueCenterInTube IsUniqueCenterInTube.isLogRegular_of_modelBoundsTaylorNorm IsUniqueCenterInTube.le_of_isCenterInBlowup IsUniqueCenterInTube.le_of_isPrincipalSubmodule IsUniqueCenterInTube.isMonomialSubmodule_span_of_le IsUniqueCenterInTube.isMonomialSubmodule_of_isPrincipalSubmodule IsUniqueCenterInTube.exists_eq_idealNorm_and_pos_and_le IsUniqueCenterInTube.isPrincipalSubmodule_of_isCenterInBlowup IsUniqueCenterInTube.pullback_eq_span IsUniqueCenterInTube.isLogRegular_of_le_of_isMonomialSubmodule IsUniqueCenterInTube.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe IsUniqueCenterInTube.modelBoundsTaylorNorm_of_isMonomialSubmodule ExistsIdealSeeingOnRegion Hypotheses MonomialIdealStrictlyStable IsPrincipalSubmodule.span_of_le IsStableUnderIdealOps existsUnique_isCenterInBlowup exists_hasUniqueCenter exists_finite_spanIn_eq_of_isCoherentIdeal spanIn_eq_self_of_isCoherentIdeal subset_of_isCoherentIdeal spanIn_singleton_one
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup hiding isStable_of_pull_eq_mulIdeal_powIdeal
open Desingularization.SemistableReduction.BlowupFamilies.NormalizedBlowupComposition.StablePullback
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupCompOfStable_of_blowupProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k) (hM : NormalizedBlowupModelProperties k) (hS : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) :
    Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup.NormalizedBlowupCompOfStable k := by
  intro K _ _ j F c J c' J' hc hF2 hc'
  have hX := F.var
  have hJ := hc.1.1
  have hW := (hN.var hX hJ).1
  have hJ' := hc'.1.1
  obtain ⟨d₀, hd⟩ := hBC hX hJ hJ'
  obtain ⟨hpull, hnbl⟩ := hd (d₀ + 1) (Nat.le_succ d₀)
  have hmod : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X J) := hM.isModel_blowup (hM.self F).1 hc.1
  have hopen : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup F.X J) (Desingularization.LogRegularModels.normalizedBlowup F.X J) := ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, hRA, hsub⟩ := hV.pt hW hR
    exact ⟨A, hA, hRA, hsub⟩⟩
  have hq1 : F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X J) (Desingularization.LogRegularModels.pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F _ _ _ hmod hopen hc.1
  have hq2 := (hM.qops hmod hopen hq1 hc'.1).2.2.1 (d₀ + 1)
  have hq3 := (hM.qops hmod hopen hq2 hc'.1).1
  obtain ⟨h1, -, h3, h4⟩ := hCG hX hW hq3.1
  refine ⟨Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup F.X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback F.X J) (d₀ + 1)) J'), d₀ + 1, ⟨?_, ?_⟩, hnbl, hpull⟩
  · exact ⟨h1, h4 F.G F.inv (hM.var hmod).2.1 hq3.2.1, fun R hR => by
      rw [hId.pull_self hX F.idl hR]; exact h3 F.π F.idl hq3.2.2 R hR⟩
  · exact isStable_of_pullback_eq_mul_pow hB hV hId hIc hN hN2 hS c c' d₀ hJ hc.2 hF2 hc'.2 hpull h1 hq1.2.2 hc'.1.2.2

end Desingularization.SemistableReduction.BlowupFamilies.NormalizedBlowupComposition
