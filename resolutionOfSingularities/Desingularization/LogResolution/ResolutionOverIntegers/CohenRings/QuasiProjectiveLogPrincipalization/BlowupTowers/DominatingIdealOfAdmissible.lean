import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RegularLogBlowupDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂] [FaithfulSMul Λ K] [FaithfulSMul Λ K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {mt : ℕ} {t : Fin mt → Λ} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.exists_dominatingIdeal_of_isAdmissibleIdeal (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) (hPt : ValuativePointProperties Λ)
    (hTo : UntiltPointHasSeminorm Λ t) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ t) (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ t)
    (hPQ : PullToExtensionIsAdmissible Λ) (hPL : ExistsBoundaryPowLeOnRadiusTorsor Λ Vp t) (hConstOnBallOfDominated : ConstOnUnitBallOfDominatedByMonomials Λ Vp t) (hDominatedOfConstOnBall : DominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary Λ Vp t)
    (hCP : ConstOnUnitBallOfPrincipal Λ Vp t) (hConstOnUnitBallOfRadiusTorsor : ConstOnUnitBallOfRadiusTorsor Λ Vp t) (hTO : RadiusTorsorDominatesBase Λ) (hUU : RadiusQuotientIsUnitOverTorsor Λ) (hCD : ExistsCenterInDescent Λ)
    (hLC : NormalizedBlowupCompOnRadiusTorsor Λ t)
    {F : EquivariantBoundaryVariety Λ K 0} {F₂ : EquivariantBoundaryVariety Λ K₂ (0 + 1)} {T : K₂} {r₀ : ℕ}
    (hsc : BoundaryContainsParameters F t) (hp₂ : F₂.p = p) (hsc₂ : BoundaryContainsParameters F₂ t) (hπ₂ : ∀ R ∈ F₂.X, IsPrincipalAt F₂.π R)
    (hT1 : RadiusHypothesisPersists (Vp := Vp) (t := t) F₂ (fun _ _ => False) (fun _ => True))
    (hG2 : ExistsStableLogBlowupPrincipalizing Vp F (IsHomogeneousCosupported F) κ t) (hG1 : ExistsStableIdealOfGoodOpen Vp F₂ (IsHomogeneousCosupported F₂) (fun _ => True) κ t)
    (hT0 : StablePrincipalization.RadiusTorsorResolutionIsDomain Vp F F₂ (fun _ => True) (fun _ => True))
    (hTow : ExistsBlowupTowerOfStablePullback (Vp := Vp) (t := t) F₂ (fun _ _ => False) (IsHomogeneousCosupported F₂) (fun _ => True))
    (hT4 : PrincipalAtTowerTop (Vp := Vp) (t := t) F₂ (fun _ _ => False) (fun _ => True) κ)
    (hT5 : ConstancyPreservedByTowerLevel (Vp := Vp) (t := t) F₂ (fun _ _ => False) (fun _ => True))
    (hWin : WindowPropertiesWithoutLevelIdeals (Vp := Vp) (t := t) F₂ (fun _ _ => False) (IsHomogeneousCosupported F₂) (fun _ => True))
    (hSK : StablePullbackOnBlowupOpen (Vp := Vp) (t := t) F₂ (fun _ _ => False) (IsHomogeneousCosupported F₂) (fun _ => True))
    (hDescentFromRadiusTorsor : DescentFromRadiusTorsor Vp F F₂ (IsHomogeneousCosupported F) (fun _ => True) (fun _ => True) κ t) (hDescentOpenOfOpen : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenOfOpen F F₂ (fun _ => True))
    (hDescentOpenInLogBlowup : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenInLogBlowup F F₂ (fun _ => True))
    (hAC : MonicPolynomialsHaveRoots Vp) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ) (hCy : UntiltFieldIsValued Vp) (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t F) (hBE₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t F₂)
    (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hr₀ : 0 < r₀) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (htr : RadiusExponentLargeEnough p F₂ r₀) (hQP : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F))
    (s₀ I : IdealSheaf Λ K) (hs : F.IsAdmissibleIdeal F.X s₀) (hIq : F.IsAdmissibleIdeal F.X I) (hw₀ : ∃ w ∈ F.normSphere, IsDominatedByMonomials F s₀ unitIdeal w) :
    ExistsRegularLogBlowupDescent F s₀ I := by
  obtain ⟨m, hm1, hm2, hm3, hsnc, hVd, hcen⟩ := exists_normalizedBlowup_isSncDomain Vp hB hV hI hN hGO hsc hπ hG2 hAC hBoundedSeminormsArePullbacks hBE hs hw₀
  set V := normalizedBlowup (blowupLogRegularLocus F s₀) m with hVdef
  obtain ⟨m₀, V₀, hm01, hm02, hm03, hV₀e, hV₀d, hq, hlift, L, Vs, Is, Js, Ds, hTX⟩ :=
    exists_radiusTorsor_blowupTower Vp hB hV hI hM hAC hBoundedSeminormsArePullbacks hT0 hTow hT4 hWin hSK hPQ hPL hRadiusTorsor hr₀ hπ htr hQP hVd hIq
  obtain ⟨w₀, hw₀L, hw₀P⟩ := hw₀
  obtain ⟨R₀, hR₀, hc₀⟩ := hcen w₀ hw₀L hw₀P
  obtain ⟨w₂₀, ⟨hw₂₀t, hw₂₀L⟩, -⟩ := hlift w₀ ⟨mem_tube_of_mem_normSphere hw₀L hR₀ hc₀, hw₀L⟩
  obtain ⟨-, -, R₂₀, hR₂₀, hc₂₀⟩ := hw₂₀t
  have hcs₀ := exists_isCentredAt_of_isBlowupTower Vp hN hM hTX hw₂₀L.1 ⟨R₂₀, hR₂₀, hc₂₀⟩
  have hvar := isNormalVariety_of_isBlowupTower Vp hV hM hTX (fun i hi => by obtain ⟨R, hR, -⟩ := hcs₀ i hi; exact ⟨R, hR⟩)
  have hv0 : IsNormalVariety V₀ ∧ ToricExtension.LiesOver V₀ F₂.X := by
    have h := hvar 0 (Nat.zero_le _); rw [hTX.1] at h; exact ⟨h.1, h.2.1⟩
  obtain ⟨⟨WL, hWL, hVLW⟩, hsncL, hinvL, -⟩ := hTX.2.1 L le_rfl
  obtain ⟨⟨W0, hW0, hV0W⟩, hne0, hsnc0, hinv0, -⟩ := hV₀d
  have hneL : (Vs L).Nonempty := by obtain ⟨R, hR, -⟩ := hcs₀ L le_rfl; exact ⟨R, hR⟩
  obtain ⟨sL, hsL, hsLo⟩ := hG1 hAC hBoundedSeminormsArePullbacks hBE₂ (Vs L) WL hWL hVLW hneL hinvL
    (fun R hR => isLogRegular_of_isStrictNormalCrossingsPrincipal (hsncL R hR)) trivial
  obtain ⟨s0, hs0, hs0o⟩ := hG1 hAC hBoundedSeminormsArePullbacks hBE₂ V₀ W0 hW0 hV0W hne0 hinv0
    (fun R hR => isLogRegular_of_isStrictNormalCrossingsPrincipal (hsnc0 R hR)) trivial
  obtain ⟨Vst, hVst1, hVst2, hVst3⟩ := hEQ K₂ (0 + 1) F₂ hsc₂ 1 ![sL, s0] ![Vs L, V₀] (by
    intro l; fin_cases l
    · exact ⟨hsL.1, hsLo, hneL, hinvL, hsncL⟩
    · exact ⟨hs0.1, hs0o, hne0, hinv0, hsnc0⟩)
  obtain ⟨mmL, hmmL1, hmmL2, hmmL3, hVstL, hsncsL⟩ := hVst1 0
  obtain ⟨mm0, hmm01, hmm02, hmm03, hVst0, hsncs0⟩ := hVst1 1
  change IsCoherentIdeal (Vs L) mmL at hmmL1
  change F₂.G.IsHomogeneousIdeal (Vs L) mmL at hmmL2
  change ∀ R ∈ Vs L, IsMonomialIdealAt (frameBoundaryIdeal F₂) mmL R at hmmL3
  change Vst 0 = normalizedBlowup (Vs L) mmL at hVstL
  change IsCoherentIdeal V₀ mm0 at hmm01
  change F₂.G.IsHomogeneousIdeal V₀ mm0 at hmm02
  change ∀ R ∈ V₀, IsMonomialIdealAt (frameBoundaryIdeal F₂) mm0 R at hmm03
  change Vst 1 = normalizedBlowup V₀ mm0 at hVst0
  have hVLv := (hvar L le_rfl).1
  have hinvS : F₂.G.IsCoveredByHomogeneousCharts (Vst 0) := by rw [hVstL]; exact (hN.var hVLv hmmL1).2.2.2 F₂.G hinvL hmmL2
  have hWHs := hT1 hAC
    (fun _ _ _ _ _ _ _ _ _ => trivial) (Vs L) (Vst 0) (pullback V₀ (principalIdeal T)) mmL r₀ (hTX.2.1 L le_rfl)
    (Or.inr ⟨mmL, hmmL1, hmmL2, hmmL3, hVstL⟩) hinvS hsncsL
  have hqmmL : F₂.IsAdmissibleIdeal (Vs L) mmL := isAdmissibleIdeal_of_isMonomialIdealAt hV hI hVLv hmmL1 hmmL2 hmmL3
  have cenS : ∀ w₂ ∈ F₂.tube F₂.X, ∀ R ∈ Vs L, w₂.IsCentredAt R → ∃ R' ∈ Vst 0, w₂.IsCentredAt R' := by
    intro w₂ hw R hR hc
    rw [hVstL]; exact exists_isCentredAt_normalizedBlowup hN hM hWL hVLW hinvL hqmmL hw hR hc
  have hneS : (Vst 0).Nonempty := by
    obtain ⟨R, hR, hc⟩ := hcs₀ L le_rfl
    obtain ⟨R', hR', -⟩ := cenS w₂₀ hw₂₀L.1 R hR hc
    exact ⟨R', hR'⟩
  obtain ⟨WS, hWS, hSW⟩ := hWHs.1
  have hSv := isNormalVariety_of_isOpenSubspace hV hM hWS hSW hneS
  have hSd : IsSncDomain F₂ (fun _ => True) (Vst 0) := ⟨⟨WS, hWS, hSW⟩, hneS, hsncsL, hinvS, trivial⟩
  have hUS := hUU K K₂ 0 F F₂ T r₀ (Vst 0) hr₀ hRadiusTorsor hπ hSv.2 (fun R hR => PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hSv.1 hR)
  obtain ⟨hDgood, -, ⟨t₀, ht₀, hDo⟩, hDpr⟩ := hDescentFromRadiusTorsor hAC hBoundedSeminormsArePullbacks hBE T r₀ (Vst 0) hr₀ hπ hRadiusTorsor hSd hUS
  have hVX : ToricExtension.LiesOver V F.X := by
    obtain ⟨W, hW, hVW⟩ := hVd.1; exact (isNormalVariety_of_isOpenSubspace hV hM hW hVW hVd.2.1).2
  have hSL : ToricExtension.LiesOver (Vst 0) (Vs L) := by rw [hVstL]; exact liesOver_normalizedBlowup _ _
  have hV₀t : ToricExtension.LiesOver V₀ (radiusTorsor F V r₀ T) := by rw [hV₀e]; exact liesOver_normalizedBlowup _ _
  have htr0 := exists_dominates_of_over_radiusTorsor hTO hr₀ hRadiusTorsor hπ hVd hV₀t
  have htrS := exists_dominates_of_over_radiusTorsor hTO hr₀ hRadiusTorsor hπ hVd (liesOver_trans hSL (liesOver_trans (hvar L le_rfl).2.2 hV₀t))
  have hprI : ∀ R ∈ Vst 0, IsPrincipalAt (pullToExtension F.X I) R := by
    intro R hR
    obtain ⟨R', hR', hd⟩ := hSL R hR
    obtain ⟨R₀', hR₀', hd0⟩ := (hvar L le_rfl).2.2 R' hR'
    obtain ⟨RV, hRV, hdV⟩ := htr0 R₀' hR₀'
    obtain ⟨R₁, hR₁, hd1⟩ := hVX RV hRV
    have hlR := PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hSv.1 hR
    have hlR' := PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hVLv hR'
    have hl0 := PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hv0.1 hR₀'
    obtain ⟨g, hg⟩ := hTX.2.2.2 R' hR'
    rw [pullback_pullToExtension hV hI F.var hv0.1 hR₀' hlR' hd0 (isLocalSubalgebra_comapBase hlR') (isLocalSubalgebra_comapBase hl0) hR₁
      (dominates_trans hdV hd1)] at hg
    exact isPrincipalAt_pullToExtension_of_dominates hV F.var hd (isLocalSubalgebra_comapBase hlR) (isLocalSubalgebra_comapBase hlR') hR₁
      (dominates_trans (dominates_comapBase hd0) (dominates_trans hdV hd1)) ⟨g, hg⟩
  have hprs : ∀ R ∈ Vst 0, IsPrincipalAt (pullToExtension F.X s₀) R := by
    intro R hR
    obtain ⟨RV, hRV, hdV⟩ := htrS R hR
    obtain ⟨R₃, hR₃, hd3⟩ := exists_dominates_of_mem_normalizedBlowup hRV
    have hR₃n : R₃ ∈ normalizedBlowup F.X s₀ := hR₃.1
    obtain ⟨R₁, hR₁, hd31⟩ := exists_dominates_of_mem_normalizedBlowup hR₃n
    obtain ⟨g, hg⟩ := (hN.var F.var hs.1).2.2.1 R₃ hR₃n
    have hloc3 : IsLocalSubalgebra R₃ := PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV (hN.var F.var hs.1).1 hR₃n
    exact ⟨_, pullToExtension_eq_spanIn_singleton_of_pullback hV hI F.var (isLocalSubalgebra_comapBase (PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hSv.1 hR)) hR₁ hd31 hloc3
      (dominates_trans hdV hd3) hg⟩
  refine ⟨m, t₀, descent (K := K) F₂ r₀ (Vst 0), hm1, hm2, hm3, hsnc, ht₀.1, hDo.1,
    fun R hR => ⟨(hDgood R hR).1, hDpr I hIq hprI R hR, hDpr s₀ hs hprs R hR⟩, fun w hwL hwP => ?_⟩
  obtain ⟨RV, hRV, hcV⟩ := hcen w hwL hwP
  obtain ⟨w₂, ⟨hw₂t, hw₂L⟩, hres⟩ := hlift w ⟨mem_tube_of_mem_normSphere hwL hRV hcV, hwL⟩
  obtain ⟨-, -, R₂, hR₂, hc₂⟩ := hw₂t
  have hcs := exists_isCentredAt_of_isBlowupTower Vp hN hM hTX hw₂L.1 ⟨R₂, hR₂, hc₂⟩
  obtain ⟨RL, hRL, hcL⟩ := hcs L le_rfl
  obtain ⟨RS, hRS, hcS⟩ := cenS w₂ hw₂L.1 RL hRL hcL
  refine ⟨hCD K K₂ 0 F F₂ T r₀ (Vst 0) (Vst 0) w₂ w hr₀ hπ hRadiusTorsor hSd hUS (isOpenSubspace_self hV hSv.1) hinvS hw₂L
    ⟨RS, hRS, hcS⟩ hres, fun hPSI => ?_⟩
  obtain ⟨P, hP⟩ := hBE₂ w₂ ⟨hw₂L.1, idealNorm_boundaryIdeal_lt_one hw₂L⟩
  have hPi : ∀ i ≤ L, P ∈ boundaryPoints (Vp := Vp) (t := t) F₂ (Vs i) := fun i hi => by
    obtain ⟨R, hR, hc⟩ := hcs i hi; exact mem_boundaryPoints_of_liesOver_of_isCentredAt hw₂L hP hR hc
  have hP0 : P ∈ boundaryPoints (Vp := Vp) (t := t) F₂ V₀ := mem_boundaryPoints_of_liesOver_of_isCentredAt hw₂L hP hR₂ hc₂
  have hsncT : ∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) m₀, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R := by rw [← hV₀e]; exact hsnc0
  have hCT' := hConstOnUnitBallOfRadiusTorsor K K₂ 0 F F₂ T r₀ V m₀ I w w₂ P hr₀ hRadiusTorsor hπ hVd hm01 hm02 hm03 hsncT hIq hwL hw₂L hres
    (fun Q hQo hQp => hConstOnBallOfDominated K 0 F s₀ I m w Q hs hIq hm1 hm2 hm3 hsnc hwL hPSI hQo hQp) hP (hV₀e ▸ hP0)
  rw [← hV₀e] at hCT'
  have h0 : IsConstOnUnitBall F₂ V₀ V₀ (pullback V₀ (pullToExtension F.X I)) P :=
    constantOnDisc_congr (fun R hR => (hI.pull_self hv0.1 hq.1 hR).symm) hCT'
  have hch := constantOnDisc_of_isBlowupTower Vp hB hV hI hPt hTo hCy hAC hT5 hTX hvar hq hinv0 hPi h0 L le_rfl
  have hLX := hvar L le_rfl
  have hPSa : IsDominatedByMonomials F₂ sL s0 w₂ := isDominatedByMonomials_of_unitDisc_subset Vp hN hPt hTo hCy hDominatedOfConstOnBall hCP hp₂ hsc₂ hπ₂ hsL.1 hs0.1 hsLo hs0o hsncL hsnc0 hLX.1
    hv0.1 hLX.2.1 hv0.2 hw₂L hRL hcL hR₂ hc₂ hP (hPi L le_rfl) hP0 (fun Q hQ => (hch.2 Q).1 hQ)
  have hPSb : IsDominatedByMonomials F₂ s0 sL w₂ := isDominatedByMonomials_of_unitDisc_subset Vp hN hPt hTo hCy hDominatedOfConstOnBall hCP hp₂ hsc₂ hπ₂ hs0.1 hsL.1 hs0o hsLo hsnc0 hsncL hv0.1
    hLX.1 hv0.2 hLX.2.1 hw₂L hR₂ hc₂ hRL hcL hP hP0 (hPi L le_rfl) (fun Q hQ => (hch.2 Q).2 hQ)
  obtain ⟨RC, ⟨hRC0, hRC1⟩, hcC⟩ := hVst3 1 w₂ hw₂L (mem_tube_of_mem_normSphere hw₂L hRL hcL) (mem_tube_of_mem_normSphere hw₂L hR₂ hc₂) hPSa hPSb
  obtain ⟨hO1, hO2, hOinv⟩ := hVst2 1
  obtain ⟨RD, hRD, hcD⟩ := hCD K K₂ 0 F F₂ T r₀ (Vst 0) (Vst 0 ∩ Vst 1) w₂ w hr₀ hπ hRadiusTorsor hSd hUS hO1 hOinv hw₂L
    ⟨RC, ⟨hRC0, hRC1⟩, hcC⟩ hres
  have hsub := (hDescentOpenOfOpen T r₀ (Vst 0) (Vst 0 ∩ Vst 1) hr₀ hπ hRadiusTorsor hSd hUS hO1 hOinv).1
  rw [hV₀e] at hmm01 hmm02 hmm03 hVst0
  obtain ⟨m'', hm''1, hm''2, hm''3, hm''e⟩ := hLC K K₂ 0 F F₂ T r₀ V m₀ mm0 hsc hr₀ hRadiusTorsor hπ hVd hm01 hm02 hm03 hsncT
    hmm01 hmm02 hmm03
  rw [← hm''e] at hVst0
  obtain ⟨m', hm'1, hm'2, hm'3, hm'o⟩ := hDescentOpenInLogBlowup V T r₀ m'' (Vst 0 ∩ Vst 1) hVd hπ hr₀ hRadiusTorsor hm''1 hm''2 hm''3
    (by rw [← hVst0]; exact hsncs0) (by rw [← hVst0]; exact hO2) ⟨RC, hRC0, hRC1⟩ hOinv
  exact ⟨m', hm'1, hm'2, hm'3, RD, hsub hRD, hm'o.1 hRD, hcD⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
