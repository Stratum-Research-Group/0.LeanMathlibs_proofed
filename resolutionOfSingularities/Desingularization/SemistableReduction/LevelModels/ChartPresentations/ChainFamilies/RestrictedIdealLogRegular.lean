import Desingularization.SemistableReduction.SeriesFamilies.RestrictIdealBoundary
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedIdealCharts
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedIdealPrincipal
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
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K'] [Desingularization.PerfectBaseField k]

theorem one_mem_of_one_mem_restrictIdeal (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (hRB : NormalizedClosureProperties k)
    (A : UniformizerFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hξX : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStableIdeal φ) (R' : Subalgebra k K') (R : Subalgebra k A.K) (hBel : LiesOverPoint A.space ρ R' R)
    (hloc : BirationalAlgebra.IsLocalSubalgebra R') (h1' : (1 : K') ∈ restrictIdeal A.space ρ φ R') : (1 : A.K) ∈ φ R := by
  obtain ⟨-, -, -, -, hform, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  rw [hform φ R' R hloc hBel] at h1'
  obtain ⟨hRX, hRξ, hdom⟩ := hBel
  by_contra hn
  have hat := hI.at_pt (isOpenSubspace_self hV A.F.var) hφ.1.1 hRX
  obtain ⟨O, -, hRO, -⟩ := hV.pt A.F.var hRX
  have hRloc : BirationalAlgebra.IsLocalSubalgebra R := (hB.spec_iff.1 hRO).1
  have hsubNonU : φ R ⊆ Desingularization.LogRegularModels.nonUnits R := by
    intro f hf
    refine ⟨hat.1 hf, fun hu => hn ?_⟩
    have := Submodule.smul_mem (Submodule.span R (φ R)) (⟨f⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hf)
    rw [← hat.2.1]
    simpa [Desingularization.LogRegularModels.spanIn, Subalgebra.smul_def, inv_mul_cancel₀ hu.2.1] using this
  have himg : residueImageSet ρ (φ R) ⊆ Desingularization.LogRegularModels.nonUnits R' := by
    rintro z ⟨f, hf, rfl⟩
    apply hdom.2
    refine ⟨Subalgebra.mem_map.2 ⟨f, hat.1 hf, rfl⟩, fun hu => ?_⟩
    obtain ⟨hh, hhR, hhe⟩ := Subalgebra.mem_map.1 hu.2.2
    have hhR' : (hh : A.K) ∈ R := hhR
    have h1 : ρ (f * hh - 1) = 0 := by
      rw [map_sub, map_mul, map_one]
      change ρ f * ρ hh - 1 = 0
      rw [hhe, mul_inv_cancel₀ hu.2.1, sub_self]
    have hnu : ¬ Desingularization.LogRegularModels.IsUnitIn ξ ((f * hh - 1 : ξ) : A.K) := (hρ.2 _).1 h1
    have hmemR : ((f * hh - 1 : ξ) : A.K) ∈ R := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]
      exact R.sub_mem (R.mul_mem (hat.1 hf) hhR') R.one_mem
    have hnR : ((f * hh - 1 : ξ) : A.K) ∈ Desingularization.LogRegularModels.nonUnits R :=
      ⟨hmemR, fun hu' => hnu ⟨(f * hh - 1).2, hu'.2.1, hRξ hu'.2.2⟩⟩
    have hfh : (f : A.K) * hh ∈ Desingularization.LogRegularModels.nonUnits R := by rw [mul_comm]; exact mul_mem_nonUnits hhR' (hsubNonU hf)
    have : (1 : A.K) ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [← hB.nonU_add hRloc]
      have e : (1 : A.K) = (f : A.K) * hh - ((f * hh - 1 : ξ) : A.K) := by simp
      rw [e]
      exact Submodule.sub_mem _ (Submodule.subset_span hfh) (Submodule.subset_span hnR)
    exact this.2 (isUnitIn_one R)
  have : (1 : K') ∈ Desingularization.LogRegularModels.nonUnits R' := by
    rw [← hB.nonU_add hloc]; exact Submodule.span_mono himg h1'
  exact this.2 (isUnitIn_one R')

theorem isLogRegular_restrictIdeal (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (hRB : NormalizedClosureProperties k) (hCB : ConsequencesOfCut k)
    (A : UniformizerFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {r c : ℕ} (hξX : ξ ∈ A.space)
    (hρ : IsResidueMap ξ ρ) (hφ : A.IsStableIdeal φ)
    (hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c)
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) (h1' : (1 : K') ∈ restrictIdeal A.space ρ φ R') :
    Desingularization.LogRegularModels.IsLogRegular (restrictIdeal A.space ρ φ) R' := by
  obtain ⟨R, hBel, hspec⟩ := id hR'
  have hloc : BirationalAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  have h1R := one_mem_of_one_mem_restrictIdeal hB hI hV hRB A hξX hρ hφ R' R hBel hloc h1'
  obtain ⟨hRX, hRξ, -⟩ := id hBel
  obtain ⟨O, hOc, hRO, -⟩ := hV.pt A.F.var hRX
  have hess : IsEssentiallyFiniteType R := ⟨O, hOc.1, hOc.2.1, hRO⟩
  have hξR : ξ ∈ Desingularization.LogRegularModels.spec R := (hV.gen A.F.var hRX).2 ⟨hξX, hRξ⟩
  obtain ⟨-, -, hnorm, ⟨C, -⟩, -⟩ := hCB A.F.π ξ R ρ r c hess hξR hρ (hcut R hRX hRξ h1R)
  obtain ⟨-, -, hpts, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  have he : R' = residueImage ρ R := ((hpts R hRX hRξ).2.2.2.1 hnorm R').1 ⟨hR', hBel⟩
  subst he
  exact ⟨logCoordOfRadicalEq C (radical_eq_of_one_mem h1' rfl)⟩

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ExistsRestrictedFrame
