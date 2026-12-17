import Desingularization.SemistableReduction.SeriesFamilies.RestrictIdealLogSmooth
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.BoundaryCoordMonomials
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
import Desingularization.SemistableReduction.LevelModels.StableIdeals.UnitMinor
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictionPreservesMonomialsAndUnits
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isCutOutByBoundary_of_isSncCut {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {ϖ : K} {ξ R : Subalgebra k K} {r : ℕ}
    (h : Desingularization.SemistableReduction.LevelSubrings.IsSncCut π ϖ ξ R r) : IsCutOutByBoundary π ξ R r 0 := by
  obtain ⟨C, hC, hr, hcl, -⟩ := h
  refine ⟨C, ⟨Fin.elim0, fun a => Fin.elim0 a⟩, hC, hr, ?_⟩
  rw [hcl]
  congr 1
  ext x
  simp

theorem uniformizer_mem_nonUnits_of_le (hVar : NormalVarietyProperties k) (hCoherentIdeal : CoherentIdealProperties k) (A : UniformizerFrame k) {ξ R : Subalgebra k A.K} (hvert : A.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ)
    (hRX : R ∈ A.space) (hRξ : R ≤ ξ) : A.ϖ ∈ Desingularization.LogRegularModels.nonUnits R := by
  have hϖπ : A.ϖ ∈ A.F.π R := by
    rw [A.hπ]
    exact mem_spanIn_of_mem R rfl
  exact ⟨idealSheaf_apply_subset hVar hCoherentIdeal A.F.var A.F.idl hRX hϖπ,
    fun hu => hvert.2 ⟨hRξ hu.1, hu.2.1, hRξ hu.2.2⟩⟩

theorem one_notMem_pullback_boundaryIdeal_of_le (hVar : NormalVarietyProperties k) (hCoherentIdeal : CoherentIdealProperties k) (A : UniformizerFrame k) {ξ R : Subalgebra k A.K} (hvert : A.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ)
    (hRX : R ∈ A.space) (hRξ : R ≤ ξ) : (1 : A.K) ∉ Desingularization.LogRegularModels.pullback A.F.X A.F.π R := by
  rw [hCoherentIdeal.pull_self A.F.var A.F.idl hRX, A.hπ]
  intro h1
  obtain ⟨a, ha, he⟩ := mem_spanIn_singleton_iff.mp h1
  have hn := uniformizer_mem_nonUnits_of_le hVar hCoherentIdeal A hvert hRX hRξ
  exact hn.2 (isUnitIn_of_mul_eq_one hn.1 ha (by rw [he]; ring))

theorem logSubmersive_restrictIdeal_word_induced (hBase : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdeal : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) (hCoeffSpan : CoeffSpanProperties k) (hKeep : CoeffPreservationProperties k)
    (hTor : HasTorusPresentations k) (hChF : ChainFamilyProperties k) (hIndF : ResidueMapInducedPresentationProperties k)
    (hCB : ConsequencesOfCut k) (hTS : StratumSncForTrace k) (hSncLogCoord : SncLogCoordProperties k) (hRB : NormalizedClosureProperties k) (hUV : Desingularization.SemistableReduction.LevelSubrings.LogSubmersiveRestrictionAtCut k)
    (A : UniformizerFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
    (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r : ℕ) (hξ : ξ ∈ A.space) (hvert : A.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ) (hr : 0 < r) (hρ : IsResidueMap ξ ρ)
    (hS : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable A.c (closureIdeal ξ)) (hφ : IsPrincipalStable A φ) (h1 : (1 : A.K) ∈ φ ξ)
    (hcut1 : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → Desingularization.SemistableReduction.LevelSubrings.IsSncCut A.F.π A.ϖ ξ R r) (hV2 : Desingularization.SemistableReduction.LevelSubrings.NoUnitRadiusOnZeroLocus A ξ φ)
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) (R : Subalgebra k A.K) (hB : LiesOverPoint A.space ρ R' R)
    (m : ChartFamily A.F.X) (hm : m ∈ A.c.M) (q : LocalPresentation k A.K) (hq : q ∈ m.presAt R) (t' q' : LocalPresentation k K')
    (ht : Induces ξ ρ A.c.tor t') (hq' : Induces ξ ρ q q') (hT : Desingularization.LogRegularModels.IsUnitIn R' q'.T) :
    IsLogSubmersive (restrictIdeal A.space ρ φ) R' (composeList [t', q']) := by
  classical
  have hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r 0 :=
    fun R hR hle hu => isCutOutByBoundary_of_isSncCut (hcut1 R hR hle hu)
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hinv : A.F.G.IsCoveredByInvariantCharts A.space := A.F.inv
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal A.space A.F.π := A.F.idl
  obtain ⟨hRX, hRξ, hdom⟩ := hB
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hφ.1.1.1
  obtain ⟨g, hg⟩ := hφ.2 R hRX
  have hgφ : g ∈ φ R := by
    rw [hg]
    exact mem_spanIn_of_mem R rfl
  have hgR : g ∈ R := idealSheaf_apply_subset hVar hCoherentIdeal hX hφI hRX hgφ
  have hgξ : g ∈ ξ := hRξ hgR
  have hgu : Desingularization.LogRegularModels.IsUnitIn ξ g := by
    have h2 : (1 : A.K) ∈ Desingularization.LogRegularModels.spanIn ξ {g} := by
      rw [hCoherentIdeal.gen hX hφI hRX hξ hRξ, hg] at h1
      exact spanIn_subset_spanIn (spanIn_mono_subalgebra hRξ _) h1
    obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp h2
    exact isUnitIn_of_mul_eq_one hgξ hh (by rw [he]; ring)
  have hMt : ChainFamilyStability.IsChainPresentation A.c R A.c.tor := Or.inl rfl
  have hMq : ChainFamilyStability.IsChainPresentation A.c R q := Or.inr ⟨m, hm, hq⟩
  obtain ⟨hkt, htT, -⟩ := hChF.mapsCoeffsInto_of_isMember A.c hX hinv hRX hMt
  obtain ⟨hkq, hqT, -⟩ := hChF.mapsCoeffsInto_of_isMember A.c hX hinv hRX hMq
  have hRpt : IsPoint R := isPoint_of_mem hVar hX hRX
  obtain ⟨hRL, hRN, -⟩ := hBase.pt hRpt
  have hqTu : Desingularization.LogRegularModels.IsUnitIn R q.T := by
    obtain ⟨-, -, ⟨hTξ, hT'⟩, -⟩ := hq'
    by_contra hn
    have h2 := mem_nonUnits_residueImage hρ hRξ hRL ⟨q.T, hTξ⟩ ⟨hqT, hn⟩
    apply (hdom.2 h2).2
    rw [← hT']
    exact hT
  have hφR : (1 : A.K) ∈ φ R := by
    by_contra hn
    exact hV2 R hRX hRξ hn m hm q hq hqTu
  have hps : Desingularization.LogRegularModels.pullback A.F.X A.F.π R = A.F.π R := hCoherentIdeal.pull_self hX hπ hRX
  have hE : IsEssentiallyFiniteType R := isEssentiallyFiniteType_of_mem hVar hX hRX
  have hπR0 : A.F.π R ⊆ R := idealSheaf_apply_subset hVar hCoherentIdeal hX hπ hRX
  have hπR : Desingularization.LogRegularModels.pullback A.F.X A.F.π R ⊆ R := by
    rw [hps]
    exact hπR0
  have hne : ∃ f ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R, f ≠ 0 := by
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hTe⟩ := hCoherentIdeal.at_pt (isOpenIn_self hVar hX) hπ hRX
    exact ⟨f, by rw [hps, hTe]; exact mem_spanIn_of_mem R hfT, hf0⟩
  obtain ⟨Cc, hC, -, hclC, -⟩ := hcut1 R hRX hRξ hφR
  have hMono : ∀ i, (Cc.e i : A.K) ∈ Desingularization.LogRegularModels.monomials A.F.π R := fun i => boundaryCoord_mem_monomials hSncLogCoord Cc hE hC hπR0 i
  have hξs : ξ ∈ Desingularization.LogRegularModels.spec R := (hVar.gen hX hRX).mpr ⟨hξ, hRξ⟩
  have hgen : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (Cc.e i : A.K)) := by
    refine nonUnits_eq_spanIn_boundaryCoords hBase hSncLogCoord Cc hE hC hξs (MM := Desingularization.LogRegularModels.monomials A.F.π R) (fun m hm => hm) ?_
    rw [hclC]
    apply spanIn_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_spanIn_of_mem R ⟨i, rfl⟩, hMono i⟩
  have hπg : A.F.π R ⊆ Desingularization.LogRegularModels.radical R {g} := by
    have := hφ.1.1.2.2 R hRX
    rw [hg, rad_spanIn, hps] at this
    exact this
  have hlast : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (Cc.e i : A.K) → ∀ ξ' ∈ Desingularization.LogRegularModels.spec R, ξ' ≤ ξ → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' (Cc.e i : A.K) → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' g :=
    fun i => not_isUnitIn_of_not_isUnitIn_monomial hVar hCoherentIdeal hCB hX A.F.π φ hπ hφI hξ hρ hcut hRX hgφ (hMono i)
  obtain ⟨-, hnorm, -, -⟩ := hTS ξ R ρ (A.F.π R) Cc ⟨g, hgξ⟩ hE hξs hρ hC hgen hgR hgu hπg hlast
  have hres := hRB A.space ξ ρ hX hξ hρ
  have hR'eq : R' = residueImage ρ R :=
    ((hres.2.2.1 R hRX hRξ).2.2.2.1 hnorm R').mp ⟨hR', hRX, hRξ, hdom⟩
  subst hR'eq
  have hL' : IsLocalSubalgebra (residueImage ρ R) := isLocalSubalgebra_of_mem_restrictSpace hBase hR'
  have hresI : restrictIdeal A.space ρ φ (residueImage ρ R) = Desingularization.LogRegularModels.spanIn (residueImage ρ R) (residueImageSet ρ (φ R)) :=
    hres.2.2.2.2.1 φ (residueImage ρ R) R hL' ⟨hRX, hRξ, hdom⟩
  have hR'pt : IsPoint (residueImage ρ R) := by
    obtain ⟨O, hO, hRO, hOX⟩ := hVar.pt hX hRX
    have hOR : O ≤ R := (hBase.spec_iff.mp hRO).2.1
    obtain ⟨-, hN, hNiff, -⟩ := hres.2.2.2.1 O hO hOX (hOR.trans hRξ)
    exact ⟨_, hN, (hNiff _).mpr ⟨hR', R, hRO, hRX, hRξ, hdom⟩⟩
  have hU1 : (1 : K') ∈ restrictIdeal A.space ρ φ (residueImage ρ R) := by
    rw [hresI]
    exact mem_spanIn_of_mem _ ⟨1, by simpa using hφR, map_one ρ⟩
  have hbd : ∀ f ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R,
      HasCoeffsIn (Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback A.F.X A.F.π R)) ((composeList [A.c.tor, q]).τ f) := by
    have hkπt : PreservesCoeffs A.c.tor.τ (A.F.π R) :=
      (hTor.invIdl_iff A.c.isTor hinv hπ).mp A.F.πinv R hRX
    have hk : PreservesCoeffs (composeList [A.c.tor, q]).τ (Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback A.F.X A.F.π R)) := by
      apply hCoeffSpan.word_keeps _ (S := Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback A.F.X A.F.π R))
        ⟨R.zero_mem, 1, by simpa using zero_mem_spanIn R _⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h <;> rw [h]
      · apply hKeep.krad _ hkt hπR
        intro f hf d
        rw [hps] at hf ⊢
        exact subset_rad (idealSheaf_apply_subset hVar hCoherentIdeal hX hπ hRX) (hkπt f hf d)
      · apply hKeep.krad _ hkq hπR
        intro f hf d
        have h2 := A.c.πst m hm R hRX q hq f hf d
        exact mem_radical_of_mem_integralClosure hπR (hkq f (hπR hf) d) h2
    intro f hf d
    exact hk f (subset_rad hπR hf) d
  have hcutP : Desingularization.SemistableReduction.LevelSubrings.IsSncCut (Desingularization.LogRegularModels.pullback A.F.X A.F.π) A.ϖ ξ R r := by
    unfold Desingularization.SemistableReduction.LevelSubrings.IsSncCut
    rw [hps]
    exact hcut1 R hRX hRξ hφR
  have hqϖ : q.τ A.ϖ = C A.ϖ := by
    obtain ⟨i, rfl, -⟩ := hq
    exact A.fixes_uniformizer.2 m hm i
  have hunit := A.unitV m hm R hRX (uniformizer_mem_nonUnits_of_le hVar hCoherentIdeal A hvert hRX hRξ) q hq hqTu
  exact hUV (Desingularization.LogRegularModels.pullback A.F.X A.F.π) A.ϖ ξ R ρ r A.c.tor q t' q' hE hRpt hπR hne hξs hRξ hρ hr hcutP ht hq'
    A.fixes_uniformizer.1 hqϖ hkt hkq (hS R hRX _ (Or.inl rfl)) (hS R hRX _ (Or.inr ⟨m, hm, hq⟩)) htT hqT hR'pt hbd hunit
    (restrictIdeal A.space ρ φ) hU1

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictionPreservesMonomialsAndUnits
