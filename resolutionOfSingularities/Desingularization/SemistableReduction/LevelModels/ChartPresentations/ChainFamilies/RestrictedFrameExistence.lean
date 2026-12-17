import Desingularization.SemistableReduction.SeriesFamilies.RestrictedFrame
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedIdealCharts
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedIdealPrincipal
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedIdealLogRegular
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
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
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame hiding exists_invariant_chart_of_mem_restrictSpace one_mem_of_one_mem_restrictIdeal isOpenIn_self isPrincipalAt_restrictIdeal rad_eq_of_one_mem logCoordOfRadicalEq good_restrictIdeal_of_isCutOutByBoundary
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ExistsRestrictedFrame
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsRestrictedFrame_of_hasTorusPresentations (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : BirationalAlgebra.GradingProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k)
    (hNI : BirationalAlgebra.NormalizationInvariant k) (hT : HasTorusPresentations k) (hRB : SingularLocusIdeals.NormalizedClosureProperties k) (hCB : SingularLocusIdeals.ConsequencesOfCut k) : ExistsRestrictedFrame k := by
  intro A ξ K' _ _ ρ φ r c hξX hρ hSSt hφ h1 hcut
  obtain ⟨O, -, hOi, hξO, -⟩ := A.F.inv ξ hξX
  have hind := iSupIndep_imageGradingPiece_of_sum_eq_zero (residue_eq_zero_of_sum_eq_zero hB hG hT hρ hOi hξO A.c.isTor (by
    have h0 := hSSt ξ hξX A.c.tor (Or.inl rfl)
    refine (congrArg (PreservesCoeffs A.c.tor.τ) ?_).mp h0
    ext f
    exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩))
  have hfr := exists_eq_div_homogeneous_residue hB hG hρ hOi hξO
  refine ⟨{ X := _, G := imageGrading A.F.G ξ ρ hρ hind hfr, π := _,
            var := (hRB A.space ξ ρ A.F.var hξX hρ).1, inv := ?_, idl := ?_, πinv := ?_, reg := ?_ },
    ?_, rfl, rfl, fun l x => mem_imageGradingPiece_iff⟩
  · intro R' hR'
    obtain ⟨A', S', hc, hi, hs, hsub, -⟩ :=
      exists_homogeneous_affineChart_generating_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', hc, hi, hs, hsub⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨A', S', hc, -, hs, -, hg, -, hne⟩ :=
      exists_homogeneous_affineChart_generating_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hs, hg, hne⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨A', S', hc, hi, hs, -, hg, hh, -⟩ :=
      exists_homogeneous_affineChart_generating_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hi, hs, hg, hh⟩
  · intro R' hR' h1'
    exact isLogRegular_restrictIdeal hB hI hV hRB hCB A hξX hρ hφ.1 hcut R' hR' h1'
  · intro R' hR'
    exact Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ExistsRestrictedFrame.isPrincipalAt_restrictIdeal hB hI hV hRB A hξX hρ hφ.1 hφ.2 R' hR'

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
