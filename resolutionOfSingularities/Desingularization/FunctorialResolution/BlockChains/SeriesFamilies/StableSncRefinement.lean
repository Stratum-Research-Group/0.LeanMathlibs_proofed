import Desingularization.SemistableReduction.SeriesFamilies.StableSncRefinement
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MonomialQuotientStable
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.existsStableSncRefinement_of_closureExtensionProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hNb : NormalizedBlowupChartDescription k) (hM : NormalizedBlowupModelProperties k) (hCG : ClosureExtensionProperties k)
    (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hCL : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k) (hBB : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.BlowupCompositionStable k) (hGO : GoodLocusIsOpen k) (hTR : ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableSncRefinement k := by
  intro A s hs
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.F.X := A.F.var
  have hmX : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := hM.isModel_blowup hmX hs.1
  obtain ⟨hWv, hWinv, -, -, -, -⟩ := hM.var hmW
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨-, c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) hs hWo
  have hover : ∀ (J : Desingularization.LogRegularModels.IdealSheaf k A.K), BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) J) (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := by
    rintro J R' ⟨R, hR, -, -, -, -, -, -, hd⟩
    exact ⟨R, hR, hd⟩
  obtain ⟨hGo, -, -⟩ := hGO A.K A.j A.F _ hmW
  by_cases hGne : ({R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} : Desingularization.LogRegularModels.Model k A.K).Nonempty
  swap
  · refine ⟨s, hs, ?_, fun R hR _ => hR, fun R' _ R hR _ hgood => (hGne ⟨R, hR, hgood⟩).elim⟩
    intro R hR
    exact ⟨R, hR, le_rfl, subset_rfl⟩
  have hGv := hV.openVar _ _ _ hWv hGo hGne
  obtain ⟨V', ⟨m, hmidl, hmmono, rfl⟩, hsnc, hsub⟩ := hTR A.K A.j A.F _ _ hmW hGo (fun R hR => hR.2)
  have hJ' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' _ m := hSt.mono c' hmW hWo hWinv _ m hGo hmidl hmmono
  have hJs : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c _ m := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.isStrictlyStable_transfer_symm_of_samePresentations A.c c' hct hsame hGo.1 hJ'
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} m A.uniformizerIdeal := by
    intro R hR
    obtain ⟨A₁, hA₁, hRA₁, hA₁G⟩ := hGo.2 R hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hSgen⟩ := hmidl A₁ hA₁ hA₁G
    have hfm : f ∈ m R := by rw [hSgen R hRA₁]; exact Submodule.subset_span hfS
    have hne : (m R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h' := hmmono R hR
      unfold Desingularization.LogRegularModels.IsMonomialIdeal at h'
      rw [h] at h'
      rw [h'] at hfm
      simp [Desingularization.LogRegularModels.spanIn] at hfm
      exact hf0 hfm
    obtain ⟨g, hgm, hgM⟩ := hne
    intro x hx
    obtain ⟨h1, n, h2⟩ := hgM.2.2 hx
    exact ⟨h1, n, SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.singleton_subset_iff.2 hgm)) h2⟩
  obtain ⟨I, d, hIst, hnbl, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.extendStrictlyStableIdeal_of_closureExtensionProperties k hV hI hM hCG hSt hCL hBB A s _ m hs hGo hGne hJs hcos
  obtain ⟨hCi, hCeq, -, -⟩ := hCG hWv hGv hmidl
  have hres := (hNb.res hWv hCi hGo).1
  have hcong := hNb.congr hCeq
  refine ⟨I, hIst, ?_, ?_, ?_⟩
  · rw [hnbl]; exact hover _
  · intro R hR hRs
    have h1 := hsub R ⟨hR, hRs.elim fun C _ => ⟨C⟩⟩ hRs
    rw [← hcong, hres] at h1
    rw [hnbl]
    exact h1.1
  · intro R' hR' R hR hdom hgood
    rw [hnbl] at hR'
    have hRG : R ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} := ⟨hR, hgood⟩
    have h1 : R' ∈ Desingularization.LogRegularModels.normalizedBlowup {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} m := by
      rw [← hcong, hres]; exact ⟨hR', R, hRG, hdom⟩
    refine ⟨hsnc R' h1, hdom, ?_⟩
    obtain ⟨A₁, hA₁, hRA₁, -⟩ := hV.pt hWv hR
    have hnoeth := (hB.pt ⟨A₁, hA₁, hRA₁⟩).2.2.2.1
    obtain ⟨S₀, hS₀sub, hS₀fin, hS₀span⟩ :=
      hB.fin_span (S := m R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R) hnoeth (fun x hx => hx.2.1)
    have hmR : m R = Desingularization.LogRegularModels.spanIn R S₀ := by rw [hS₀span]; exact hmmono R hRG
    obtain ⟨s₀, hs₀S, -, hspec⟩ := (hNb.at_pt hGv hmidl hRG hmR).1 ⟨h1, hdom.1⟩
    refine ⟨(fun f => f / s₀) '' S₀, hS₀fin.image _, ?_, hspec⟩
    rintro e ⟨a, ha, rfl⟩
    exact ⟨a, (hS₀sub ha).2, s₀, (hS₀sub hs₀S).2, rfl⟩

end Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal
