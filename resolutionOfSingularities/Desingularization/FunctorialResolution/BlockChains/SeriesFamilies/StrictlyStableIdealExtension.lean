import Desingularization.SemistableReduction.SeriesFamilies.StrictlyStableIdealExtension
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.isMember_iff_of_samePresentations {V V' : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c') {R : Subalgebra k K} (hR : R ∈ V') (p : LocalPresentation k K) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c' R p ↔ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p := by
  obtain ⟨h1, h2⟩ := exists_mem_of_forall₂ hs
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember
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

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.isStrictlyStable_transfer_of_samePresentations {V V' W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c') (hW : W ⊆ V') {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c W J) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' W J :=
  ⟨h.1, fun R hR p hp => h.2 R hR p ((_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.isMember_iff_of_samePresentations c c' ht hs (hW hR) p).1 hp)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.isStrictlyStable_transfer_symm_of_samePresentations {V V' W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c') (hW : W ⊆ V') {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' W J) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c W J :=
  ⟨h.1, fun R hR p hp => h.2 R hR p ((_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.isMember_iff_of_samePresentations c c' ht hs (hW hR) p).2 hp)⟩

end

variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.extendStrictlyStableIdeal_of_closureExtensionProperties (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k) (hCG : ClosureExtensionProperties k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k)
    (hCL : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k) (hBB : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.BlowupCompositionStable k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k := by
  intro A s V J hs hVo hVne hJ hcos
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.F.X := A.F.var
  have hmX : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := hM.isModel_blowup hmX hs.1
  obtain ⟨hWv, hWinv, -, hπW, -, -⟩ := hM.var hmW
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨-, c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) hs hWo
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar _ V _ hWv hVo hVne
  have hJ' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' V J := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.isStrictlyStable_transfer_of_samePresentations A.c c' hct hsame hVo.1 hJ
  have hcl : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) (Desingularization.LogRegularModels.extendByClosure V J) := hSt.close c' hWv hWinv hVv hJ'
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

end Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal
