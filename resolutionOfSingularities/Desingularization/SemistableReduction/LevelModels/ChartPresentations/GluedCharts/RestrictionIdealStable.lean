import Desingularization.SemistableReduction.SncBlowups.StableRestrictIdeal
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.RestrictionCoefficients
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
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.BallFamilies
universe u

namespace RestrictionPreservesStability

open Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack
theorem spanIn_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  simp [Desingularization.LogRegularModels.spanIn]

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isStable_restrictionIdeal_of_isRestriction (hR : NormalizedClosureProperties k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hTor : HasTorusPresentations k)
    (hK : CoeffPreservationProperties k) (A : UniformizerFrame k) {K' : Type u} [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (hres : IsRestriction A.F F' A.c c' ρ φ) (hφ : A.IsStableIdeal φ)
    (σ : Desingularization.LogRegularModels.IdealSheaf k A.K) (hσ : A.IsStableIdeal σ) (hφσ : ∀ R ∈ A.space, φ R ⊆ Desingularization.LogRegularModels.radical R (σ R)) :
    c'.IsStable F'.X (restrictIdeal A.space ρ σ) := by
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  obtain ⟨-, -, -, hRc, hRf, -⟩ := hR A.space ξ ρ hXv hres.mem hres.res
  have hbel : ∀ R' ∈ F'.X, ∃ R, LiesOverPoint A.space ρ R' R := by
    intro R' hR'
    rw [hres.X_eq] at hR'
    obtain ⟨R, hBel, -⟩ := hR'
    exact ⟨R, hBel⟩
  have hform : ∀ J R' R, R' ∈ F'.X → LiesOverPoint A.space ρ R' R → restrictIdeal A.space ρ J R' = Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (J R)) :=
    fun J R' R hR' hb => hRf J R' R (isLocalSubalgebra_of_mem hB hV F'.var hR') hb
  have hIdl : Desingularization.LogRegularModels.IsCoherentIdeal F'.X (restrictIdeal A.space ρ σ) := by
    apply hI.loc
    intro R' hR'
    have hR'r : R' ∈ restrictSpace A.space ρ := hres.X_eq ▸ hR'
    obtain ⟨R, hBel, -⟩ := id hR'r
    obtain ⟨hRX, hRξ, hdom⟩ := hBel
    obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hXv hRX
    have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
    obtain ⟨-, hNch, hNiff, hNgen⟩ := hRc O hO hOX (hOR.trans hRξ)
    obtain ⟨S, -, hSO, -, hSgen⟩ := hσ.1.1 O hO hOX
    obtain ⟨Sφ, -, hSφO, -, hSφgen⟩ := hφ.1.1 O hO hOX
    have hR'N : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) := (hNiff R').2 ⟨hR'r, R, hRO, ⟨hRX, hRξ, hdom⟩⟩
    refine ⟨_, residueImageSet ρ S, hNch, hR'N, hNgen σ S ⟨hSO, hSgen⟩, ?_⟩
    by_contra hall
    push Not at hall
    have hNX : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ⊆ F'.X := by
      rw [hres.X_eq]; exact fun R'' h => ((hNiff R'').1 h).1
    obtain ⟨S', -, -, ⟨f', hf'S, hf'0⟩, hS'gen⟩ := F'.idl _ hNch hNX
    have hf'π : f' ∈ F'.π R' := by rw [hS'gen R' hR'N]; exact Submodule.subset_span hf'S
    rw [hres.π_eq R' hR', (hNgen φ Sφ ⟨hSφO, hSφgen⟩).2 R' hR'N] at hf'π
    have hz : ∀ z ∈ residueImageSet ρ Sφ, z = 0 := by
      rintro z ⟨s, hs, rfl⟩
      have hsφ : (s : A.K) ∈ φ R := by rw [hSφgen R hRO]; exact Submodule.subset_span hs
      obtain ⟨-, n, hn⟩ := hφσ R hRX hsφ
      rw [hSgen R hRO, spanIn_spanIn] at hn
      obtain ⟨hx, hx'⟩ := span_le_preimageSubmodule ρ hRξ hdom.1 (hSO.trans hOR) hn
      rw [Submodule.span_eq_bot.2 hall, Submodule.mem_bot] at hx'
      have he : (⟨(s : A.K) ^ n, hx⟩ : ξ) = s ^ n := Subtype.ext (by simp)
      rw [he, map_pow] at hx'
      exact (pow_eq_zero_iff'.1 hx').1
    have hf'm : f' ∈ Submodule.span R' (residueImageSet ρ Sφ) := hf'π
    rw [Submodule.span_eq_bot.2 hz, Submodule.mem_bot] at hf'm
    exact hf'0 hf'm
  have hInv : F'.G.IsInvariantIdeal F'.X (restrictIdeal A.space ρ σ) := by
    refine (hTor.invIdl_iff c'.isTor F'.inv hIdl).2 fun R' hR' => ?_
    obtain ⟨R, hBel⟩ := hbel R' hR'
    rw [hform σ R' R hR' hBel]
    have hkR' : PreservesCoeffs c'.tor.τ (R' : Set K') := hTor.keeps_sp c'.isTor F'.inv R' hR'
    have hkσ : PreservesCoeffs A.c.tor.τ (σ R) := (hTor.invIdl_iff A.c.isTor A.F.inv hσ.1.1).1 hσ.1.2.1 R hBel.1
    intro f hf
    refine hK.kspan c'.tor.τ hkR' ?_ f hf
    rintro z ⟨g, hg, rfl⟩ d
    obtain ⟨hN, -, -, hc⟩ := hres.tor
    obtain ⟨hgξ, heq⟩ := hc g d
    rw [heq]
    exact Submodule.subset_span ⟨⟨_, hgξ⟩, hkσ g hg _, rfl⟩
  have hCos : Desingularization.LogRegularModels.IsCosupportedIn F'.X (restrictIdeal A.space ρ σ) (Desingularization.LogRegularModels.pullback F'.X F'.π) := by
    intro R' hR'
    rw [hI.pull_self F'.var F'.idl hR', hres.π_eq R' hR']
    obtain ⟨R, hBel⟩ := hbel R' hR'
    rw [hform φ R' R hR' hBel, hform σ R' R hR' hBel]
    apply spanIn_subset_radical
    rintro z ⟨f, hf, rfl⟩
    obtain ⟨hfR, n, hn⟩ := hφσ R hBel.1 hf
    have hσsub := subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hσ.1.1 hBel.1
    rw [hσsub.2] at hn
    refine ⟨hBel.2.2.1 (mem_residueImage ρ hfR), n, ?_⟩
    rw [spanIn_spanIn]
    have hn' : (f : A.K) ^ n ∈ Submodule.span R (σ R) := Submodule.subset_span hn
    obtain ⟨hx, hx'⟩ := span_le_preimageSubmodule ρ hBel.2.1 hBel.2.2.1 hσsub.1 hn'
    have he : (⟨(f : A.K) ^ n, hx⟩ : ξ) = f ^ n := Subtype.ext (by simp)
    rw [he, map_pow] at hx'
    exact hx'
  have hFam : ∀ m' ∈ c'.M, m'.IsStable F'.X (restrictIdeal A.space ρ σ) := by
    intro m' hm' R' hR' p' hp' f hf
    obtain ⟨m, hm, hrel⟩ := forall₂_exists_of_mem_right hres.lifts hm'
    obtain ⟨R, hBel⟩ := hbel R' hR'
    obtain ⟨p, hp, hind⟩ := (hrel R' hR' R hBel).1 p' hp'
    have hkR' := preservesCoeffs_of_mem_presAt hB hV hK F'.var m' hR' hp'
    rw [hform σ R' R hR' hBel] at hf ⊢
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal R' (Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (σ R))) = Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.integralClosureIdeal R' (residueImageSet ρ (σ R))) := by
      rw [hIc.span.2.1, hIc.span.1]
    rw [e1]
    refine hK.kspan p'.τ hkR' ?_ f hf
    rintro z ⟨g, hg, rfl⟩ d
    obtain ⟨hN, -, -, hc⟩ := hind
    obtain ⟨hgξ, heq⟩ := hc g d
    rw [heq]
    have hσsub := subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hσ.1.1 hBel.1
    have hicl := hσ.2 m hm R hBel.1 p hp g hg (Finsupp.equivMapDomain (finCongr hN) d)
    exact Submodule.subset_span (map_mem_integralClosureIdeal ρ hBel.2.1 hBel.2.2.1 hσsub.1 hgξ hicl)
  exact ⟨⟨hIdl, hInv, hCos⟩, hFam⟩

end RestrictionPreservesStability
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
