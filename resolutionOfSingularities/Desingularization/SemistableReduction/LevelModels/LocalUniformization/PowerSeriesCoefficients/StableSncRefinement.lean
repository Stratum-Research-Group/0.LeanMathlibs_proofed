import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialQuotientOfStableIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem existsStableSncRefinement (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hNb : NormalizedBlowupProperties vk) (hM : ModelProperties vk) (hCG : ExtendByClosureProperties vk)
    (hSt : StabilityProperties vk) (hCL : ChainLiftsToBlowup vk) (hBB : BlowupOfBlowupIsStableBlowup vk) (hGO : GoodLocusIsOpen vk) (hTR : SemistableRefinementExists vk) :
    ExistsStableSncRefinement vk := by
  intro A s hs
  have hXv : IsSeparatedVariety A.F.X := A.F.var
  have hmX : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsAdmissibleBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hmX hs.1
  obtain ⟨hWv, hWinv, -, -, -, -⟩ := hM.var hmW
  have hWo : IsOpenSubspace (normalizedBlowup A.F.X s) (normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨-, c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (normalizedBlowup A.F.X s) hs hWo
  have hover : ∀ (J : IdealSheaf vk A.K), CommutativeAlgebra.IsOver (normalizedBlowup (normalizedBlowup A.F.X s) J) (normalizedBlowup A.F.X s) := by
    rintro J R' ⟨R, hR, -, -, -, -, -, -, hd⟩
    exact ⟨R, hR, hd⟩
  obtain ⟨hGo, -, -⟩ := hGO A.K A.j A.F _ hmW
  by_cases hGne : ({R ∈ normalizedBlowup A.F.X s | HasLogCoordinates (pullback A.F.X A.F.π) R} : ModelSpace vk A.K).Nonempty
  swap
  · refine ⟨s, hs, ?_, fun R' _ R hR _ hgood => (hGne ⟨R, hR, hgood⟩).elim⟩
    intro R hR
    exact ⟨R, hR, le_rfl, subset_rfl⟩
  have hGv := hV.openVar _ _ _ hWv hGo hGne
  obtain ⟨V', ⟨m, hmidl, hmmono, rfl⟩, hsnc⟩ := hTR A.K A.j A.F _ _ hmW hGo (fun R hR => hR.2)
  have hJ' : IsStrictlyStable c' _ m := hSt.mono c' hmW hWo hWinv _ m hGo hmidl hmmono
  have hJs : IsStrictlyStable A.c _ m := isStrictlyStable_of_samePresentations_symm A.c c' hct hsame hGo.1 hJ'
  have hcos : IsCosupportedIn {R ∈ normalizedBlowup A.F.X s | HasLogCoordinates (pullback A.F.X A.F.π) R} m A.boundaryIdeal := by
    intro R hR
    obtain ⟨A₁, hA₁, hRA₁, hA₁G⟩ := hGo.2 R hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hSgen⟩ := hmidl A₁ hA₁ hA₁G
    have hfm : f ∈ m R := by rw [hSgen R hRA₁]; exact Submodule.subset_span hfS
    have hne : (m R ∩ monomials (pullback A.F.X A.F.π) R).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h' := hmmono R hR
      unfold IsMonomialIdeal at h'
      rw [h] at h'
      rw [h'] at hfm
      simp [span] at hfm
      exact hf0 hfm
    obtain ⟨g, hgm, hgM⟩ := hne
    intro x hx
    obtain ⟨h1, n, h2⟩ := hgM.2.2 hx
    exact ⟨h1, n, SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.singleton_subset_iff.2 hgm)) h2⟩
  obtain ⟨I, d, hIst, hnbl, -⟩ := strictlyStableIdealExtends vk hV hI hM hCG hSt hCL hBB A s _ m hs hGo hGne hJs hcos
  obtain ⟨hCi, hCeq, -, -⟩ := hCG hWv hGv hmidl
  have hres := (hNb.res hWv hCi hGo).1
  have hcong := hNb.congr hCeq
  refine ⟨I, hIst, ?_, ?_⟩
  · rw [hnbl]; exact hover _
  · intro R' hR' R hR hdom hgood
    rw [hnbl] at hR'
    have hRG : R ∈ {R ∈ normalizedBlowup A.F.X s | HasLogCoordinates (pullback A.F.X A.F.π) R} := ⟨hR, hgood⟩
    have h1 : R' ∈ normalizedBlowup {R ∈ normalizedBlowup A.F.X s | HasLogCoordinates (pullback A.F.X A.F.π) R} m := by
      rw [← hcong, hres]; exact ⟨hR', R, hRG, hdom⟩
    refine ⟨hsnc R' h1, hdom, ?_⟩
    obtain ⟨A₁, hA₁, hRA₁, hA₁G⟩ := hGo.2 R hRG
    obtain ⟨S₁, hS₁fin, -, -, hS₁gen⟩ := hmidl A₁ hA₁ hA₁G
    obtain ⟨S₀, hS₀sub, hS₀fin, hS₀span⟩ :=
      hB.fin_span (S := m R ∩ monomials (pullback A.F.X A.F.π) R)
        ⟨S₁, hS₁fin, by rw [← hS₁gen R hRA₁]; exact hmmono R hRG⟩ (fun x hx => hx.2.1)
    have hmR : m R = span R S₀ := by rw [hS₀span]; exact hmmono R hRG
    obtain ⟨s₀, hs₀S, -, hspec⟩ := (hNb.at_pt hGv hmidl hRG hmR).1 ⟨h1, hdom.1⟩
    refine ⟨(fun f => f / s₀) '' S₀, hS₀fin.image _, ?_, hspec⟩
    rintro e ⟨a, ha, rfl⟩
    exact ⟨a, (hS₀sub ha).2, s₀, (hS₀sub hs₀S).2, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends
