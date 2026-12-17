import Desingularization.SemistableReduction.SeriesFamilies.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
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
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StrictlyStableIdealExtends
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses MonomialIdealStrictlyStable IsStableUnderIdealOps
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u

theorem forall₂_exists_mem {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) : (∀ a ∈ l₁, ∃ b ∈ l₂, P a b) ∧ (∀ b ∈ l₂, ∃ a ∈ l₁, P a b) := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons.2 (Or.inl rfl), hab⟩
      · obtain ⟨b', hb', h'⟩ := ih.1 x hx
        exact ⟨b', List.mem_cons.2 (Or.inr hb'), h'⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, List.mem_cons.2 (Or.inl rfl), hab⟩
      · obtain ⟨a', ha', h'⟩ := ih.2 y hy
        exact ⟨a', List.mem_cons.2 (Or.inr ha'), h'⟩

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem isChainPresentation_iff_of_torus_eq {V V' : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : SamePresentations c c') {R : Subalgebra k K} (hR : R ∈ V') (p : LocalPresentation k K) : IsChainPresentation c' R p ↔ IsChainPresentation c R p := by
  obtain ⟨h1, h2⟩ := forall₂_exists_mem hs
  unfold IsChainPresentation
  rw [ht]
  constructor
  · rintro (h | ⟨m', hm', hp⟩)
    · exact Or.inl h
    · obtain ⟨m, hm, he⟩ := h2 m' hm'
      exact Or.inr ⟨m, hm, by rw [← he R hR]; exact hp⟩
  · rintro (h | ⟨m, hm, hp⟩)
    · exact Or.inl h
    · obtain ⟨m', hm', he⟩ := h1 m hm
      exact Or.inr ⟨m', hm', by rw [he R hR]; exact hp⟩

theorem stableIdeal_transfer_of_sameAt {V V' W : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : SamePresentations c c') (hW : W ⊆ V') {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : IsStrictlyStable c W J) : IsStrictlyStable c' W J :=
  ⟨h.1, fun R hR p hp => h.2 R hR p ((isChainPresentation_iff_of_torus_eq c c' ht hs (hW hR) p).1 hp)⟩

end

variable (k : Type u) [Field k]

theorem strictlyStableIdealExtends_of_stabilityProperties (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k) (hCG : ClosureExtensionProperties k) (hSt : StabilityProperties k)
    (hCL : ChainLiftsToBlowupOpen k) (hBB : NormalizedBlowupCompOfStable k) : StrictlyStableIdealExtends k := by
  intro A s V J hs hVo hVne hJ hcos
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.F.X := A.F.var
  have hmX : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := hM.isModel_blowup hmX hs.1
  obtain ⟨hWv, hWinv, -, hπW, -, -⟩ := hM.var hmW
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) hs hWo
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar _ V _ hWv hVo hVne
  have hJ' : IsStrictlyStable c' V J := stableIdeal_transfer_of_sameAt A.c c' hct hsame hVo.1 hJ
  have hcl : IsStrictlyStable c' (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) (Desingularization.LogRegularModels.extendByClosure V J) := hSt.close c' hWv hWinv hVv hJ'
  obtain ⟨hinv, -⟩ := (hSt.sinv c' hWv hWinv).1 hcl
  obtain ⟨-, hCGeq, hCGcos, -⟩ := hCG hWv hVv hJ.1
  have hcos' : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) (Desingularization.LogRegularModels.extendByClosure V J) (Desingularization.LogRegularModels.pullback A.F.X A.F.π) := by
    apply hCGcos _ hπW.1
    intro R hR
    rw [hI.pull_self hWv hπW.1 (hVo.1 hR)]
    exact hcos R hR
  have hst' : c'.IsStable (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) (Desingularization.LogRegularModels.extendByClosure V J) := ⟨⟨hinv.1, hinv.2.1, hcos'⟩, hinv.2.2⟩
  obtain ⟨I, d, hIst, hnbl, hpull⟩ := hBB A.K A.j A.F A.c s c' (Desingularization.LogRegularModels.extendByClosure V J) hs
    (List.Forall₂.imp (fun m m' h R hR => by rw [h R hR]) hsame) hst'
  refine ⟨I, d, hIst, hnbl, fun R hR => ?_⟩
  rw [hpull R (hVo.1 hR)]
  simp only [mulIdeal, hCGeq R hR]

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StrictlyStableIdealExtends
