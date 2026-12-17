import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.NormalizedBlowupPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CommonCenterTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RegularLogBlowupPair
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
universe u

variable (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ)

theorem existsRegularLogBlowupPairWithCommonCenter_of_sncResolution (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hN2 : NormalizedBlowupCalculus Λ) (hp : ValuativePointProperties Λ)
    (hM : ModelProperties Λ) (hCG : ExtensionByClosure Λ) (hM4 : ExtendByClosureMonomial Λ) (hLR : ExistsSncLogResolution Λ t) (hLC : ExistsNormalizedBlowupCompEq Λ t) (hMonomialExt : MonomialIdealExtendsFromOpen Λ t) :
    ExistsRegularLogBlowupPairWithCommonCenter Λ t := by
  intro K _ _ _ j F hsc I₀ I₁ V₀ V₁ a b Y hl0 hl1 ham hbm hCO hY
  obtain ⟨mY, hmY, rfl⟩ := hY
  obtain ⟨hAo0, hAo1, hAinv⟩ := hCO
  have hV0 := isNormalVariety_of_isRegularInvariantOpenOfModel hM hVa hl0
  have hV1 := isNormalVariety_of_isRegularInvariantOpenOfModel hM hVa hl1
  have hP0v := (hN.var hV0 ham.1).1
  have hP1v := (hN.var hV1 hbm.1).1
  obtain ⟨Ra, hRa, hRap⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.exists_isRegularLogBlowup_isPrincipalAt_of_monomial hM hVa hI hLR hsc hl0 ham
  obtain ⟨hRav, hRainv, hRaO⟩ := isNormalVariety_and_liesOver_of_isRegularLogBlowup hM hVa hI hN hN2 hl0 hRa
  have hdRa : DominatesSpace Ra (normalizedBlowup V₀ a) := dominatesSpace_normalizedBlowup_of_isPrincipalAt hVa hN2 hV0 ham.1 hRav hRaO hRap
  have hpiY := hI.pull_idl hV0 (Domination.isOpenSubspace_self hVa hRav) hRaO hmY.1
  obtain ⟨R0, hR0, hdR0, hR0p⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.exists_isRegularLogBlowup_dominatesSpace_isPrincipalAt hM hVa hI hN hN2 hLR hLC hsc hl0 hRa hpiY.1
    (hpiY.2.2 F.G hl0.2.2.2.1 hRainv hmY.2.1) (isMonomialIdealAt_pullback_of_liesOver hB hVa hI hM hl0 hmY hRav hRaO)
  obtain ⟨hR0v, hR0inv, hR0O⟩ := isNormalVariety_and_liesOver_of_isRegularLogBlowup hM hVa hI hN hN2 hl0 hR0
  have hdR0Y : DominatesSpace R0 (normalizedBlowup V₀ mY) := dominatesSpace_normalizedBlowup_of_isPrincipalAt hVa hN2 hV0 hmY.1 hR0v hR0O (fun R hR => by
    obtain ⟨g, hg⟩ := hR0p R hR
    exact ⟨g, by rw [← hI.pull_pull hV0 hRav hRaO (isLocalSubalgebra_of_mem hB hVa hR0v hR) (hdR0 R hR)]; exact hg⟩)
  have hdR0P : DominatesSpace R0 (normalizedBlowup V₀ a) := dominatesSpace_trans hdR0 hdRa
  obtain ⟨R1, hR1, hR1p⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.exists_isRegularLogBlowup_isPrincipalAt_of_monomial hM hVa hI hLR hsc hl1 hbm
  obtain ⟨hR1v, hR1inv, hR1O⟩ := isNormalVariety_and_liesOver_of_isRegularLogBlowup hM hVa hI hN hN2 hl1 hR1
  have hdR1 : DominatesSpace R1 (normalizedBlowup V₁ b) := dominatesSpace_normalizedBlowup_of_isPrincipalAt hVa hN2 hV1 hbm.1 hR1v hR1O hR1p
  have hR1' := hR1
  obtain ⟨r1, hr1, rfl, -⟩ := hR1'
  have hR0' := hR0
  obtain ⟨r0, hr0, rfl, hs0⟩ := hR0'
  have hpre0 := hVa.preim hR0v hP0v hdR0P hAo0
  have hpre1 := hVa.preim hR1v hP1v hdR1 hAo1
  have cenA : ∀ S, IsRegularLogBlowup F V₀ S → DominatesSpace S (normalizedBlowup V₀ a) → ∀ w ∈ F.tube V₀, ∀ R ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, w.IsCentredAt R →
      ∃ R' ∈ S, w.IsCentredAt R' ∧ Dominates R' R := by
    intro S hS hdS w hw R hR c
    obtain ⟨s, hs, rfl, -⟩ := hS
    obtain ⟨R', hR', c'⟩ := exists_mem_normalizedBlowup_isCentredAt hM hN hp hl0 (isAdmissibleIdeal_of_isInvariantMonomialIdeal hVa hI hV0 hs) hw
    obtain ⟨R6, hR6, d6⟩ := hdS R' hR'
    have e : R6 = R := hp.cen_uniq hP0v hR6 hR.1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization.isCentredAt_of_dominates c' d6) c
    exact ⟨R', hR', c', e ▸ d6⟩
  by_cases h0ne : {R ∈ normalizedBlowup V₀ r0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra}.Nonempty
  swap
  · refine ⟨normalizedBlowup V₀ r0, normalizedBlowup V₁ r1, hR0, hdR0Y, hR1, fun w _ h0 _ ⟨R, hR, c⟩ => ?_⟩
    obtain ⟨R', hR', -, d⟩ := cenA _ hR0 hdR0P w h0 R hR c
    exact (h0ne ⟨R', hR', R, hR, d⟩).elim
  have hR0Av : IsNormalVariety {R ∈ normalizedBlowup V₀ r0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra} :=
    hVa.openVar K _ _ hR0v hpre0.1 h0ne
  have hR0Ainv := hpre0.2 F.G hR0inv hAinv
  have hR0AV1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver {R ∈ normalizedBlowup V₀ r0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra} V₁ := by
    rintro R ⟨-, Ra, hRa, d⟩
    obtain ⟨Rv, hRv, dv⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hRa.2
    exact ⟨Rv, hRv, dominates_trans d dv⟩
  have hpin := hI.pull_idl hV1 (Domination.isOpenSubspace_self hVa hR0Av) hR0AV1 hr1.1
  have hninv := hpin.2.2 F.G hl1.2.2.2.1 hR0Ainv hr1.2.1
  have hnm := isMonomialIdealAt_pullback_of_liesOver hB hVa hI hM hl1 hr1 hR0Av hR0AV1
  obtain ⟨hc, hceq, -, hcinv⟩ := hCG hR0v hR0Av hpin.1
  obtain ⟨⟨I', hI', hSo⟩, -, -⟩ := MonomialPrincipalization.isOpenSubspace_normalizedBlowup_of_isInvariantMonomialIdeal hM hVa hI hN hN2 hl0 hr0
  have hcm := hM4 K j F (normalizedBlowup F.X I') (normalizedBlowup V₀ r0) _ (pullback V₁ r1) ⟨I', hI', rfl⟩ hSo hpre0.1 h0ne
    (fun R hR => (hs0 R hR).1) hpin.1 hnm
  obtain ⟨Y0, hY0, hdY0, hY0p⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.exists_isRegularLogBlowup_dominatesSpace_isPrincipalAt hM hVa hI hN hN2 hLR hLC hsc hl0 hR0 hc
    (hcinv F.G hR0inv hR0Ainv hninv) hcm
  obtain ⟨hY0v, -, hY0O⟩ := isNormalVariety_and_liesOver_of_isRegularLogBlowup hM hVa hI hN hN2 hl0 hY0
  have hdY0P : DominatesSpace Y0 (normalizedBlowup V₀ a) := dominatesSpace_trans hdY0 hdR0P
  have hY0AV1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver {R ∈ Y0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra} V₁ := by
    rintro R ⟨-, Ra, hRa, d⟩
    obtain ⟨Rv, hRv, dv⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hRa.2
    exact ⟨Rv, hRv, dominates_trans d dv⟩
  have hprin : ∀ R ∈ {R ∈ Y0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra}, IsPrincipalAt (pullback V₁ r1) R := by
    rintro R ⟨hR, Ra, hRa, dRa⟩
    have hRl := isLocalSubalgebra_of_mem hB hVa hY0v hR
    obtain ⟨Rr, hRr, dRr⟩ := hdY0 R hR
    obtain ⟨R6, hR6, d6⟩ := hdR0P Rr hRr
    have e : R6 = Ra := eq_of_dominates_of_isNormalVariety hVa hP0v hR6 hRa.1 hRl (dominates_trans dRr d6) dRa
    have hRrA : Rr ∈ {R ∈ normalizedBlowup V₀ r0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra} := ⟨hRr, Ra, hRa, e ▸ d6⟩
    have p1 := hI.pull_at (J := extendByClosure {R ∈ normalizedBlowup V₀ r0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra}
      (pullback V₁ r1)) hR0v hRr hRl dRr
    have p2 := hI.pull_at (J := pullback V₁ r1) hR0Av hRrA hRl dRr
    have p3 := hI.pull_pull (J := r1) hV1 hR0Av hR0AV1 hRl ⟨Rr, hRrA, dRr⟩
    obtain ⟨g, hg⟩ := hY0p R hR
    exact ⟨g, by rw [← p3, p2, ← hceq Rr hRrA, ← p1]; exact hg⟩
  have hOv := (hN2.over_iff hV1 hr1.1 (fun R (hR : R ∈ {R ∈ Y0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra}) =>
    isChartPoint_of_mem hVa hY0v hR.1) hY0AV1).1 hprin
  have claim : ∀ R ∈ {R ∈ Y0 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra},
      ∃ R1' ∈ {R ∈ normalizedBlowup V₁ r1 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra}, Dominates R R1' := by
    intro R hR
    obtain ⟨-, Ra, hRa, dRa⟩ := id hR
    obtain ⟨R1', hR1', d1⟩ := hOv R hR
    obtain ⟨R7, hR7, d7⟩ := hdR1 R1' hR1'
    have e : R7 = Ra := eq_of_dominates_of_isNormalVariety hVa hP1v hR7 hRa.2 (isLocalSubalgebra_of_mem hB hVa hY0v hR.1) (dominates_trans d1 d7) dRa
    exact ⟨R1', ⟨hR1', Ra, hRa, e ▸ d7⟩, d1⟩
  by_cases h1ne : {R ∈ normalizedBlowup V₁ r1 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra}.Nonempty
  swap
  · refine ⟨Y0, normalizedBlowup V₁ r1, hY0, dominatesSpace_trans hdY0 hdR0Y, hR1, fun w _ h0 _ ⟨R, hR, c⟩ => ?_⟩
    obtain ⟨R', hR', -, d⟩ := cenA _ hY0 hdY0P w h0 R hR c
    obtain ⟨R1', hR1', -⟩ := claim R' ⟨hR', R, hR, d⟩
    exact (h1ne ⟨R1', hR1'⟩).elim
  have hY0' := hY0
  obtain ⟨m0, hm0, rfl, hsY0⟩ := hY0'
  have hR1Av : IsNormalVariety {R ∈ normalizedBlowup V₁ r1 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra} :=
    hVa.openVar K _ _ hR1v hpre1.1 h1ne
  have hR1Ainv := hpre1.2 F.G hR1inv hAinv
  have hR1AV0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver {R ∈ normalizedBlowup V₁ r1 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra} V₀ := by
    rintro R ⟨-, Ra, hRa, d⟩
    obtain ⟨Rv, hRv, dv⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hRa.1
    exact ⟨Rv, hRv, dominates_trans d dv⟩
  have hZC : ∀ R₂ ∈ normalizedBlowup V₀ m0, ∀ R, IsLocalSubalgebra R → Dominates R R₂ →
      (∃ Rc ∈ {R ∈ normalizedBlowup V₁ r1 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra}, Dominates R Rc) →
      ∃ Rc ∈ {R ∈ normalizedBlowup V₁ r1 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra}, Dominates R₂ Rc := by
    rintro R₂ hR₂ R hRl d ⟨Rc, ⟨-, Ra, hRa, dRa⟩, dc⟩
    obtain ⟨R6, hR6, d6⟩ := hdY0P R₂ hR₂
    have e : R6 = Ra := eq_of_dominates_of_isNormalVariety hVa hP0v hR6 hRa.1 hRl (dominates_trans d d6) (dominates_trans dc dRa)
    exact claim R₂ ⟨hR₂, Ra, hRa, e ▸ d6⟩
  have hres := MonomialPrincipalization.normalizedBlowup_restrict_eq_normalizedBlowup_pullback hB hVa hI hN hN2 hV0 hR1Av hR1AV0 hm0.1 hZC
  have hpq := hI.pull_idl hV0 (Domination.isOpenSubspace_self hVa hR1Av) hR1AV0 hm0.1
  have hqs : ∀ R ∈ normalizedBlowup {R ∈ normalizedBlowup V₁ r1 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra} (pullback V₀ m0),
      IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := by
    rw [← hres]; exact fun R hR => hsY0 R hR.1
  obtain ⟨Y1, hY1, hsub⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.exists_isRegularLogBlowup_normalizedBlowup_subset hM hVa hI hN hN2 hLC hMonomialExt hsc hl1 hR1 hpre1.1 h1ne hR1Ainv hpq.1
    (hpq.2.2 F.G hl0.2.2.2.1 hR1Ainv hm0.2.1) (isMonomialIdealAt_pullback_of_liesOver hB hVa hI hM hl0 hm0 hR1Av hR1AV0) hqs
  refine ⟨normalizedBlowup V₀ m0, Y1, hY0, dominatesSpace_trans hdY0 hdR0Y, hY1, fun w _ h0 _ ⟨R, hR, c⟩ => ?_⟩
  obtain ⟨R', hR', c', d⟩ := cenA _ hY0 hdY0P w h0 R hR c
  obtain ⟨R1', hR1', d1⟩ := claim R' ⟨hR', R, hR, d⟩
  have hmem : R' ∈ {R'' ∈ normalizedBlowup V₀ m0 | ∃ R ∈ {R ∈ normalizedBlowup V₁ r1 | ∃ Ra ∈ normalizedBlowup V₀ a ∩ normalizedBlowup V₁ b, Dominates R Ra},
      Dominates R'' R} := ⟨hR', R1', hR1', d1⟩
  rw [hres] at hmem
  exact ⟨R', ⟨hR', hsub hmem⟩, c'⟩

theorem existsSncBlowupsRefiningCommonOpens_of_invariantInter (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hN2 : NormalizedBlowupCalculus Λ) (hp : ValuativePointProperties Λ)
    (hM : ModelProperties Λ) (hCG : ExtensionByClosure Λ) (hM4 : ExtendByClosureMonomial Λ) (hLR : ExistsSncLogResolution Λ t) (hLC : ExistsNormalizedBlowupCompEq Λ t) (hMonomialExt : MonomialIdealExtendsFromOpen Λ t)
    (hII : InvariantInter Λ) : ExistsSncBlowupsRefiningCommonOpens Λ t :=
  forall_leaf_stable_of_existsRegularLogBlowupPair Λ t (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.existsRegularLogBlowupPairWithCommonCenter_of_sncResolution Λ t hB hVa hI hN hN2 hp hM hCG hM4 hLR hLC hMonomialExt)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.commonCenterTransfersToDominatingLogBlowup_of_invariantInter Λ t hB hVa hI hN hN2 hp hM hLC hMonomialExt hII)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs
