import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeeingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace WindowWeakPrincipalizationOfDictionary
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

section
variable {kb : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hin : CharPosWindowHypotheses kb) (A : LocalizedFrame kb)
include hin

theorem exists_isStable_dominating_on_window (J I₀ a b : IdealSheaf kb A.K) (hJ : A.IsStable J) (hI₀ : A.IsStable I₀) (ha : A.IsStable a) (hb : A.IsStable b) (x' x : ℝ)
    (hx : x' < x) : ∃ I, A.IsStable I ∧ ∀ w ∈ A.F.normalizedTube,
      (A.idealNorm a w ≤ x * A.idealNorm b w → A.IsDominatedAt I₀ J w ∧ A.IsDominatedAt I₀ a w ∧ A.IsDominatedAt I₀ b w) →
      A.IsDominatedAt I J w ∧ (A.idealNorm a w ≤ x' * A.idealNorm b w → A.IsEquivalentAt I I₀ w) := by
  have hERp : A.PointwiseRelativeSeeing := ((hin.1 A.effectiveDim) A le_rfl).1
  by_cases hx0 : 0 < x
  · set X' : ℝ := if 0 < x' then Real.log x' else Real.log x - 1 with hX'def
    have hX' : X' < Real.log x := by
      rw [hX'def]; split_ifs with h
      · exact Real.log_lt_log h hx
      · linarith
    obtain ⟨I, hI, hprop⟩ := hERp J a b I₀ X' (Real.log x) hJ ha hb hI₀ hX'
    refine ⟨I, hI, fun w hw hyp => ?_⟩
    have pa := idealNorm_pos hin A ha hw.1
    have pb := idealNorm_pos hin A hb hw.1
    have key : ∀ y, 0 < y → (A.logIdealNorm a w - A.logIdealNorm b w ≤ Real.log y ↔ A.idealNorm a w ≤ y * A.idealNorm b w) := by
      intro y hy
      show Real.log (A.idealNorm a w) - Real.log (A.idealNorm b w) ≤ Real.log y ↔ _
      rw [← Real.log_div pa.ne' pb.ne', Real.log_le_log_iff (div_pos pa pb) hy, div_le_iff₀ pb]
    obtain ⟨h1, h2⟩ := hprop w hw (fun h => hyp ((key x hx0).1 h))
    refine ⟨h1, fun h => h2 ?_⟩
    rw [hX'def]; split_ifs with hx'0
    · exact (key x' hx'0).2 h
    · exfalso
      replace hx'0 := not_lt.mp hx'0
      have : x' * A.idealNorm b w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx'0 pb.le
      linarith
  · replace hx0 := not_lt.mp hx0
    have hπ : A.IsStable A.F.π := ((seeingProperties hin).st A).2.1
    have hπ2 : A.IsStable (powIdeal A.F.π 2) := isStable_powIdeal hin A hπ 2
    obtain ⟨I, hI, hprop⟩ := hERp J A.F.π (powIdeal A.F.π 2) I₀ (-1) 0 hJ hπ hπ2 hI₀ (by norm_num)
    refine ⟨I, hI, fun w hw _ => ?_⟩
    have e1 : A.idealNorm A.F.π w = Real.exp (-1) := hw.2
    have e2 : A.idealNorm (powIdeal A.F.π 2) w = Real.exp (-1) ^ 2 := by
      rw [idealNorm_powIdeal_of_isStable hin A hπ w (by norm_num), e1]
    have pa := idealNorm_pos hin A ha hw.1
    have pb := idealNorm_pos hin A hb hw.1
    obtain ⟨h1, -⟩ := hprop w hw (fun h => by
      exfalso
      have h' : Real.log (A.idealNorm A.F.π w) - Real.log (A.idealNorm (powIdeal A.F.π 2) w) ≤ 0 := h
      rw [e1, e2, Real.log_pow, Real.log_exp] at h'
      norm_num at h')
    refine ⟨h1, fun h => ?_⟩
    exfalso
    have : x' * A.idealNorm b w < 0 := mul_neg_of_neg_of_pos (by linarith) pb
    linarith

theorem exists_isStable_simpleNormalCrossings_refinement (I J : IdealSheaf kb A.K) (hI : A.IsStable I) (hJ : A.IsStable J) : ∃ s, A.IsStable s ∧ ∀ w ∈ A.F.tube A.space,
    A.IsDominatedAt I J w → (∃ R, IsCenterOnBlowup A.F s w R ∧ IsSimpleNormalCrossingsAt A.boundaryIdeal R ∧ IsPrincipalAt (pullback A.space J) R) ∧ A.IsEquivalentAt I s w := by
  obtain ⟨s', hs', hLR, hpr⟩ := seeingPropertiesExtension hin A I J hI hJ
  obtain ⟨s'', hs'', hov, -, hsr⟩ := simpleNormalCrossingsRefinement hin A s' hs'
  refine ⟨s'', hs'', fun w hw hsee => ?_⟩
  obtain ⟨R, hRc, hRg⟩ : IsLogRegularAtCenter A.F I w := ((seeingProperties hin).ops A I J J hI.1 hJ.1 hJ.1 w hw).2.2.2.2.1 hsee
  obtain ⟨S, hSc, hSp⟩ := hpr w hw hsee
  obtain ⟨-, hStablePrincipal⟩ := hLR w hw R S hRc hSc
  have hLBRS := hStablePrincipal hRg
  obtain ⟨hSg, -⟩ := (logBlowupProperties hin).good A.pp hI.1 hs'.1 hw hRc hSc hRg hLBRS
  obtain ⟨R'', hR''c, -⟩ := (centerProperties hin).ex hs''.1 hw
  obtain ⟨S0, hS0, hD0⟩ := hov R'' hR''c.1
  have hS0c : IsCenterOnBlowup A.F s' w S0 := ⟨hS0, hasCenter_of_dominates hR''c.2 hD0⟩
  have e : S0 = S := ((centerProperties hin).ex hs'.1 hw).unique hS0c hSc
  subst e
  obtain ⟨hsnc, hLB2⟩ := hsr R'' hR''c.1 S0 hS0 hD0 hSg
  have hLB3 := (logBlowupProperties hin).trans A.pp hI.1 hRc.1 hRg hLBRS hLB2
  obtain ⟨-, hEq, -⟩ := (logBlowupProperties hin).good A.pp hI.1 hs''.1 hw hRc hR''c hRg hLB3
  exact ⟨⟨R'', hR''c, hsnc, (centerProperties hin).pr_up hs'.1 hs''.1 hS0 hR''c.1 hD0 hSp⟩, hEq⟩

theorem exists_isStable_principalization_on_window (J I₀ a b : IdealSheaf kb A.K) (hJ : A.IsStable J) (hI₀ : A.IsStable I₀) (ha : A.IsStable a) (hb : A.IsStable b)
    (x' x : ℝ) (hx : x' < x) : ∃ s, A.IsStable s ∧ ∀ w ∈ A.F.normalizedTube,
      (A.idealNorm a w ≤ x * A.idealNorm b w → A.IsDominatedAt I₀ J w ∧ A.IsDominatedAt I₀ a w ∧ A.IsDominatedAt I₀ b w) →
      (∃ R, IsCenterOnBlowup A.F s w R ∧ IsSimpleNormalCrossingsAt A.boundaryIdeal R ∧ IsPrincipalAt (pullback A.space J) R) ∧
      (A.idealNorm a w ≤ x' * A.idealNorm b w → A.IsDominatedAt I₀ s w ∧ A.IsDominatedAt s I₀ w) := by
  obtain ⟨I, hI, hE⟩ := exists_isStable_dominating_on_window hin A J I₀ a b hJ hI₀ ha hb x' x hx
  obtain ⟨s, hs, hR⟩ := exists_isStable_simpleNormalCrossings_refinement hin A I J hI hJ
  refine ⟨s, hs, fun w hw hyp => ?_⟩
  obtain ⟨hWindowIdeal, hx'⟩ := hE w hw hyp
  obtain ⟨hc, hIs⟩ := hR w hw.1 hWindowIdeal
  refine ⟨hc, fun h => ?_⟩
  obtain ⟨hII₀, hI₀I⟩ := hx' h
  exact ⟨(seeingProperties hin).trans A I₀ I s hI₀ hI hs w hw.1 hI₀I hIs.1,
    (seeingProperties hin).trans A s I I₀ hs hI hI₀ w hw.1 hIs.2 hII₀⟩

end

end WindowWeakPrincipalizationOfDictionary
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
