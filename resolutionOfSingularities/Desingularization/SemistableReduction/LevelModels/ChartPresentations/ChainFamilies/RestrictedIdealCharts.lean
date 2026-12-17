import Desingularization.SemistableReduction.SeriesFamilies.InvariantChartRestriction
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.ResidueImageGenerators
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
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ExistsRestrictedFrame
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K']

theorem isOpenSubspace_self (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety W) :
    Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem radical_eq_of_one_mem {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {S T : Set K} (hS : (1 : K) ∈ S)
    (hT : (1 : K) ∈ T) : Desingularization.LogRegularModels.radical R S = Desingularization.LogRegularModels.radical R T := by
  have key : ∀ U : Set K, (1 : K) ∈ U → ∀ f, f ∈ Desingularization.LogRegularModels.radical R U ↔ f ∈ R := by
    intro U hU f
    refine ⟨fun h => h.1, fun h => ⟨h, 1, ?_⟩⟩
    have : (⟨f, h⟩ : R) • (1 : K) ∈ Submodule.span R U := Submodule.smul_mem _ _ (Submodule.subset_span hU)
    simpa [Desingularization.LogRegularModels.spanIn, Subalgebra.smul_def] using this
  ext f; rw [key S hS, key T hT]

def logCoordOfRadicalEq {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {π₁ π₂ : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R π₁)
    (h : Desingularization.LogRegularModels.radical R π₂ = Desingularization.LogRegularModels.radical R π₁) : Desingularization.LogRegularModels.LogCoordinates R π₂ :=
  { C with bdry := by obtain ⟨a₀, ha, hb, hr⟩ := C.bdry; exact ⟨a₀, ha, hb, h.trans hr⟩ }

variable [Desingularization.PerfectBaseField k]

theorem exists_homogeneous_affineChart_generating_restrictIdeal (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hI : CoherentIdealProperties k) (hNI : NormalizationInvariant k) (hRB : NormalizedClosureProperties k)
    (A : UniformizerFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hξX : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStableIdeal φ) (h1 : (1 : A.K) ∈ φ ξ) {hind : iSupIndep (imageGradingPiece A.F.G ξ ρ)}
    {hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece A.F.G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece A.F.G ξ ρ l, b ≠ 0 ∧ x = a / b}
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) :
    ∃ A' S', Desingularization.LogRegularModels.IsAffineChart A' ∧ (imageGrading A.F.G ξ ρ hρ hind hfr).IsInvariant A' ∧ R' ∈ Desingularization.LogRegularModels.spec A' ∧ Desingularization.LogRegularModels.spec A' ⊆ restrictSpace A.space ρ ∧
      IsGeneratedOn A' (restrictIdeal A.space ρ φ) S' ∧ (∀ f ∈ S', IsHomogeneous (imageGrading A.F.G ξ ρ hρ hind hfr) f) ∧ ∃ f ∈ S', f ≠ 0 := by
  obtain ⟨R, hBel, -⟩ := id hR'
  obtain ⟨hRX, hRξ, -⟩ := id hBel
  obtain ⟨O, hOc, hOi, hRO, hOX⟩ := A.F.inv R hRX
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hOξ : O ≤ ξ := hOR.trans hRξ
  obtain ⟨-, -, -, hch, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  obtain ⟨hξO, hNc, hspec, hgen⟩ := hch O hOc hOX hOξ
  obtain ⟨S, -, hSg, hSh, -, -⟩ := hI.inv_fin hφ.1.1 hφ.1.2.1 hOc hOi hOX
  refine ⟨_, residueImageSet ρ S, hNc, ?_, (hspec R').2 ⟨hR', R, hRO, hBel⟩, fun R'' h => ((hspec R'').1 h).1,
    hgen φ S hSg, isHomogeneous_of_mem_residueImageSet hSh, exists_ne_zero_mem_residueImageSet hB hρ hξO hSg h1⟩
  apply hNI
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hz
    exact residue_mem_iSup_homogeneous_inf_image hG hOi hOξ f hf
  · exact residueImage_fg ρ hOξ hOc.1
  · exact spansFractionField_residueImage hB hρ hξO

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ExistsRestrictedFrame
