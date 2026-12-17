import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RealPowerOfSeminorm
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ModelControlsIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.RealPowerOfNorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {kb : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra kb K] {w : SeminormPoint kb K} {R S : Subalgebra kb K}
    (c : w.HasCenterOn S) (d : Dominates S R) : w.HasCenterOn R := by
  refine ⟨d.1.trans c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ⟨fun h hu => ?_, fun h => ?_⟩⟩⟩
  · exact ((c.2 f (d.1 hf)).2.1 h) ⟨d.1 hu.1, hu.2.1, d.1 hu.2.2⟩
  · exact (c.2 f (d.1 hf)).2.2 (d.2 ⟨hf, h⟩).2

theorem exists_isStable_principalization (A : LocalizedFrame kb) (hin : CharPosWindowHypotheses kb) (hsnc : ∀ R ∈ A.space, IsSimpleNormalCrossingsAt A.boundaryIdeal R) (J' : IdealSheaf kb A.K) (hJ' : A.IsStable J') :
    ∃ s, A.IsStable s ∧ (∀ w ∈ A.F.normalizedTube, ∃ R', IsCenterOnBlowup A.F s w R' ∧ IsSimpleNormalCrossingsAt A.boundaryIdeal R' ∧ IsPrincipalAt (pullback A.space J') R') ∧
      ∀ w ∈ A.F.tube A.space, A.idealNorm A.F.π w < 1 → A.IsDominatedAt A.oneIdeal J' w → A.IsDominatedAt A.oneIdeal s w := by
  obtain ⟨hPw, hDn, hResolutionData, SF, CF, LF⟩ := hin
  have H : LocalResolutionHypotheses kb := hResolutionData.2.2.2.2.2.2.2.2
  have hSR : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableSncRefinement kb := hResolutionData.2.2.2.2.2.2.2.1
  have hone : A.IsStable A.oneIdeal := (SF.st A).1
  have hGd : ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F A.oneIdeal w := by
    intro w hw
    obtain ⟨R, hR, c⟩ := hw.2.2
    obtain ⟨C, -⟩ := hsnc R hR
    exact ⟨R, ⟨by rw [Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus.normalizedBlowup_one_eq A.F H.nv]; exact hR, c⟩, ⟨C⟩⟩
  obtain ⟨ν, hν⟩ := hDn A.K A.j A.F A.oneIdeal J' hone.1 hJ'.1
  have hPF := (hPw A.effectiveDim A le_rfl).2 ν 0 A.oneIdeal A.oneIdeal J' A.oneIdeal Fin.elim0 0 1 hone hone hJ'
    hone (fun l => l.elim0) zero_lt_one
  dsimp only at hPF
  obtain ⟨t₀, t, ht₀, -, hout⟩ := hPF
  obtain ⟨s₁, hs₁, hLR, hpr⟩ := SF.step A t₀ J' ht₀ hJ'
  obtain ⟨s₂, hs₂, hov, -, hsr⟩ := hSR A s₁ hs₁
  have key : ∀ w ∈ A.F.normalizedTube, (∃ R', IsCenterOnBlowup A.F s₂ w R' ∧ IsSimpleNormalCrossingsAt A.boundaryIdeal R' ∧ IsPrincipalAt (pullback A.space J') R') ∧
      (A.IsDominatedAt A.oneIdeal J' w → A.IsDominatedAt A.oneIdeal s₂ w) := by
    intro w hwL
    have hw := hwL.1
    have hseeone : A.IsDominatedAt A.oneIdeal A.oneIdeal w :=
      ((SF.ops A A.oneIdeal A.oneIdeal A.oneIdeal hone.1 hone.1 hone.1 w hw).2.2.2.1).2 (hGd w hw)
    obtain ⟨hsJ, -, hone_t⟩ := (hout w hwL).1 ⟨hseeone, hseeone, hν w hw (hGd w hw)⟩
    obtain ⟨R₀, hC0, hG0⟩ := (SF.ops A t₀ J' J' ht₀.1 hJ'.1 hJ'.1 w hw).2.2.2.2.1 hsJ
    obtain ⟨S, hCS, hPrS⟩ := hpr w hw hsJ
    obtain ⟨hGS, hE1, -⟩ := LF.good A.pp ht₀.1 hs₁.1 hw hC0 hCS hG0 ((hLR w hw R₀ S hC0 hCS).2 hG0)
    obtain ⟨S₂, hCS₂, -⟩ := CF.ex hs₂.1 hw
    obtain ⟨R, hR, hd⟩ := hov S₂ hCS₂.1
    have hCR : IsCenterOnBlowup A.F s₁ w R := ⟨hR, hasCenter_of_dominates hCS₂.2 hd⟩
    have hRS : R = S := (CF.ex hs₁.1 hw).unique hCR hCS
    subst hRS
    obtain ⟨hsnc2, hLB2⟩ := hsr S₂ hCS₂.1 R hCS.1 hd hGS
    obtain ⟨-, hE2, -⟩ := LF.good A.pp hs₁.1 hs₂.1 hw hCS hCS₂ hGS hLB2
    refine ⟨⟨S₂, hCS₂, hsnc2, CF.pr_up hs₁.1 hs₂.1 hCS.1 hCS₂.1 hd hPrS⟩, fun h => ?_⟩
    have h1 : A.IsDominatedAt t₀ s₂ w := SF.trans A t₀ s₁ s₂ ht₀ hs₁ hs₂ w hw hE1.1 hE2.1
    exact SF.trans A A.oneIdeal t₀ s₂ hone ht₀ hs₂ w hw (hone_t h) h1
  refine ⟨s₂, hs₂, fun w hw => (key w hw).1, fun w hw h1 h => ?_⟩
  have h0 : 0 < A.idealNorm A.F.π w := by
    obtain ⟨R, hR, c⟩ := hw.2.2
    have qπ := (SF.st A).2.1.1
    obtain ⟨f, hf, hfpos⟩ := H.np A.K A.j A.F A.F.π qπ w hw R hR c
    obtain ⟨g, -, -, -, hb, e⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.exists_mem_isMax_idealNorm_eq_toFun A.F.var qπ.1 hR c
    rw [show A.idealNorm A.F.π w = idealNorm A.F.X A.F.π w from rfl, e]
    exact hfpos.trans_le (hb f hf).2
  have hL := rpow_mem_normalizedTube A.F w hw h0 h1
  exact (modelControlsIdealAt_rpow_iff A.F _ _ w _).1 ((key _ hL).2 ((modelControlsIdealAt_rpow_iff A.F _ _ w _).2 h))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.RealPowerOfNorm
