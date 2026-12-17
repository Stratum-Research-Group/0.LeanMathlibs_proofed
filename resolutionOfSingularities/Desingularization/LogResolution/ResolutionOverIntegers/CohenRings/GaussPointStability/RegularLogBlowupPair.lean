import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

variable (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ)

theorem pairPoint_of_ballInclusion_and_blowupBall (hM3 : MonomialHullIsCoherentMonomial Λ) (hPQ : PullbackIsAdmissibleIdeal Λ) (hNV : NormalizedBlowupIsVariety Λ) (hPrincipalAtCenterOfHullBlowup : PrincipalAtCenterOfMonomialHullBlowup Λ) (hBI : MonomialBoundOfPrincipalHull Λ t)
    (hBB : MonomialBoundDescendsFromBlowup Λ t) (hMonomialBoundPrincipal : MonomialBoundOnBlowupOfPrincipal Λ t) (hPrincipalCentersDominate : PrincipalCentersDominate Λ t) : ExistsCommonCenterOfHullBlowups Λ t := by
  intro K _ _ _ j F hsc Is It Is1 It1 Vs Vt hs ht hIs1 hos hIt1 hot w hw hws hwt hp1 hp2
  have prin1 : ∀ (J : IdealSheaf Λ K), F.IsAdmissibleIdeal F.X J → ∀ R ∈ normalizedBlowup F.X J, IsPrincipalAt (pullback F.X J) R := fun J hJ =>
    (hNV K j F F.X J F.var F.inv hJ.1 hJ.2.1).2.2.1
  obtain ⟨Ts, hTs, cTs, pTs⟩ := hPrincipalAtCenterOfHullBlowup K j F Is Vs It w hs ht.1 hw hws (isMonomiallyBoundedOn_of_isDominatedByMonomials Λ hNV hs hws hp1)
  obtain ⟨Tt, hTt, cTt, pTt⟩ := hPrincipalAtCenterOfHullBlowup K j F It Vt Is w ht hs.1 hw hwt (isMonomiallyBoundedOn_of_isDominatedByMonomials Λ hNV ht hwt hp2)
  have hmt := (isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull Λ hM3 hPQ ht hs.1).2
  have hms := (isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull Λ hM3 hPQ hs ht.1).2
  have q1 : IsMonomiallyBoundedOn F Vs It1 w :=
    hBI K j F hsc Is It Vs Vt w Ts hs ht hw hws hwt hTs cTs pTs It1 hIt1
      (hBB K j F hsc It Vt _ It1 w ht hmt hIt1 hw hwt
        (hMonomialBoundPrincipal K j F hsc It Vt _ It1 w Tt ht hmt hIt1 hw hTt cTt (prin1 It1 hIt1 Tt (hot.1 hTt))))
  have q2 : IsMonomiallyBoundedOn F Vt Is1 w :=
    hBI K j F hsc It Is Vt Vs w Tt ht hs hw hwt hws hTt cTt pTt Is1 hIs1
      (hBB K j F hsc Is Vs _ Is1 w hs hms hIs1 hw hws
        (hMonomialBoundPrincipal K j F hsc Is Vs _ Is1 w Ts hs hms hIs1 hw hTs cTs (prin1 Is1 hIs1 Ts (hos.1 hTs))))
  obtain ⟨Ss, hSs, cSs, pSs⟩ := hPrincipalAtCenterOfHullBlowup K j F Is Vs It1 w hs hIt1 hw hws q1
  obtain ⟨St, hSt, cSt, pSt⟩ := hPrincipalAtCenterOfHullBlowup K j F It Vt Is1 w ht hIs1 hw hwt q2
  have d1 := hPrincipalCentersDominate K j F hsc Is It Is1 It1 Vs Vt hs ht hIs1 hos hIt1 hot w hw hws hwt Ts Tt Ss St
    hTs cTs pTs hTt cTt pTt hSs cSs pSs hSt cSt pSt
  have d2 := hPrincipalCentersDominate K j F hsc It Is It1 Is1 Vt Vs ht hs hIt1 hot hIs1 hos w hw hwt hws Tt Ts St Ss
    hTt cTt pTt hTs cTs pTs hSt cSt pSt hSs cSs pSs
  have e : Ss = St := le_antisymm d2.1 d1.1
  subst e
  exact ⟨Ss, ⟨hSs, hSt⟩, cSs⟩

theorem existsCommonLogBlowup_of_pairPoint (hM3 : MonomialHullIsCoherentMonomial Λ) (hPQ : PullbackIsAdmissibleIdeal Λ) (hPush : BlowupOfInvariantOpenIsOpenInModel Λ) (hCO : BlowupIntersectionIsCommonOpen Λ) (hPair : ExistsCommonCenterOfHullBlowups Λ t)
    (hEQo : ExistsSncBlowupsRefiningCommonOpens Λ t) : ExistsSncBlowupsCentringDominatedPoints Λ t := by
  intro K _ _ _ j F hsc m I Vs hl
  have hleaf : ∀ l, IsRegularInvariantOpenOfModel F (I l) (Vs l) := hl
  have h1 : ∀ l, ∃ I', F.IsAdmissibleIdeal F.X I' ∧ IsOpenSubspace (normalizedBlowup (Vs 0) (monomialHullPullback F (I l))) (normalizedBlowup F.X I') := fun l =>
    hPush K j F (I 0) (Vs 0) _ (hleaf 0).1 (hleaf 0).2.1 (hleaf 0).2.2.1 (hleaf 0).2.2.2.1
      (isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull Λ hM3 hPQ (hleaf 0) (hleaf l).1).1
  choose S1 hS1 hS1o using h1
  have h2 : ∀ l, ∃ I', F.IsAdmissibleIdeal F.X I' ∧ IsOpenSubspace (normalizedBlowup (Vs l) (monomialHullPullback F (I 0))) (normalizedBlowup F.X I') := fun l =>
    hPush K j F (I l) (Vs l) _ (hleaf l).1 (hleaf l).2.1 (hleaf l).2.2.1 (hleaf l).2.2.2.1
      (isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull Λ hM3 hPQ (hleaf l) (hleaf 0).1).1
  choose T1 hT1 hT1o using h2
  have ha : ∀ l, F.IsAdmissibleIdeal (Vs 0) (monomialHullPullback F (T1 l)) ∧ IsInvariantMonomialIdeal F (Vs 0) (monomialHullPullback F (T1 l)) := fun l =>
    isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull Λ hM3 hPQ (hleaf 0) (hT1 l)
  have hb : ∀ l, F.IsAdmissibleIdeal (Vs l) (monomialHullPullback F (S1 l)) ∧ IsInvariantMonomialIdeal F (Vs l) (monomialHullPullback F (S1 l)) := fun l =>
    isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull Λ hM3 hPQ (hleaf l) (hS1 l)
  obtain ⟨Vst, hc1, hpt⟩ := hEQo K j F hsc m I Vs (fun l => monomialHullPullback F (T1 l)) (fun l => monomialHullPullback F (S1 l)) hleaf
    (fun l => ⟨(ha l).2, (hb l).2, hCO K j F (I 0) (I l) (Vs 0) (Vs l) _ _ (hleaf 0).1 (hleaf 0).2.1
      (hleaf 0).2.2.2.1 (ha l).1 (hleaf l).1 (hleaf l).2.1 (hleaf l).2.2.2.1 (hb l).1⟩)
  refine ⟨Vst, fun l => ?_, fun l => ?_, fun l w hw h0 hl' hp1 hp2 => ?_⟩
  · obtain ⟨mm, hmm, hV, hs⟩ := hc1 l
    exact ⟨mm, hmm.1, hmm.2.1, hmm.2.2, hV, hs⟩
  · obtain ⟨m0, hm0, hV0, -⟩ := hc1 0
    obtain ⟨ml, hml, hVl, -⟩ := hc1 l
    rw [hV0, hVl]
    exact hCO K j F (I 0) (I l) (Vs 0) (Vs l) m0 ml (hleaf 0).1 (hleaf 0).2.1 (hleaf 0).2.2.2.1
      ⟨hm0.1, hm0.2.1, isCosupportedIn_of_isInvariantMonomialIdeal hm0 (exists_isNormalAffineChart_of_isOpenSubspace (hleaf 0).2.1)⟩
      (hleaf l).1 (hleaf l).2.1 (hleaf l).2.2.2.1
      ⟨hml.1, hml.2.1, isCosupportedIn_of_isInvariantMonomialIdeal hml (exists_isNormalAffineChart_of_isOpenSubspace (hleaf l).2.1)⟩
  · exact hpt l w hw h0 hl' (hPair K j F hsc (I 0) (I l) (S1 l) (T1 l) (Vs 0) (Vs l) (hleaf 0) (hleaf l)
      (hS1 l) (hS1o l) (hT1 l) (hT1o l) w hw h0 hl' hp1 hp2)

theorem exists_regular_stable_of_existsRegularLogBlowupPair (hP : ExistsRegularLogBlowupPairWithCommonCenter Λ t) (hT : CommonCenterTransfersToDominatingLogBlowup Λ t) {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hsc : BoundaryContainsParameters F t) {m : ℕ} (I : Fin (m + 1) → IdealSheaf Λ K) (Vs : Fin (m + 1) → PointSpace Λ K)
    (a b : Fin (m + 1) → IdealSheaf Λ K) (hl : ∀ l, IsRegularInvariantOpenOfModel F (I l) (Vs l))
    (hab : ∀ l, IsInvariantMonomialIdeal F (Vs 0) (a l) ∧ IsInvariantMonomialIdeal F (Vs l) (b l) ∧ IsCommonOpen F (normalizedBlowup (Vs 0) (a l)) (normalizedBlowup (Vs l) (b l)))
    (l : Fin (m + 1)) {Y : PointSpace Λ K} (hY : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup.IsLogBlowup F (Vs 0) Y) :
    ∃ Y₀, IsRegularLogBlowup F (Vs 0) Y₀ ∧ DominatesSpace Y₀ Y ∧ IsStableBlowup F Vs a b Y₀ l := by
  obtain ⟨Y₀, Y₁, hr0, hd, hr1, hpt⟩ :=
    hP K j F hsc (I 0) (I l) (Vs 0) (Vs l) (a l) (b l) Y (hl 0) (hl l) (hab l).1 (hab l).2.1 (hab l).2.2 hY
  refine ⟨Y₀, hr0, hd, fun Y' hr' hd' => ?_⟩
  obtain ⟨Y'', hr'', hpt'⟩ := hT K j F hsc (I 0) (I l) (Vs 0) (Vs l) Y₀ Y₁ Y' (hl 0) (hl l) hr0 hr1 hr' hd'
  exact ⟨Y'', hr'', fun w hw h0 h1 hc => hpt' w hw h0 h1 (hpt w hw h0 h1 hc)⟩

theorem forall_leaf_stable_of_existsRegularLogBlowupPair (hP : ExistsRegularLogBlowupPairWithCommonCenter Λ t) (hT : CommonCenterTransfersToDominatingLogBlowup Λ t) : ExistsSncBlowupsRefiningCommonOpens Λ t := by
  intro K _ _ _ j F hsc m I Vs a b hl hab
  have ind : ∀ n, n ≤ m + 1 → ∃ Y, IsRegularLogBlowup F (Vs 0) Y ∧ ∀ l : Fin (m + 1), l.val < n → IsStableBlowup F Vs a b Y l := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨Y₀, hr, -, -⟩ := exists_regular_stable_of_existsRegularLogBlowupPair Λ t hP hT F hsc I Vs a b hl hab 0 (Y := normalizedBlowup (Vs 0) (a 0)) ⟨a 0, (hab 0).1, rfl⟩
      exact ⟨Y₀, hr, fun l hl' => absurd hl' (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨Y, hr, hs⟩ := ih (by omega)
      obtain ⟨Y₀, hr0, hd, hs0⟩ := exists_regular_stable_of_existsRegularLogBlowupPair Λ t hP hT F hsc I Vs a b hl hab ⟨n, by omega⟩ (isLogBlowup_of_isRegularLogBlowup hr)
      refine ⟨Y₀, hr0, fun l hl' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h | h
      · exact isStableBlowup_of_dominatesSpace F Vs a b (hs l h) hd
      · have e : l = ⟨n, by omega⟩ := Fin.ext h
        rw [e]; exact hs0
  obtain ⟨Y, hr, hs⟩ := ind (m + 1) le_rfl
  have hW : ∀ l : Fin (m + 1), ∃ Y'', IsRegularLogBlowup F (Vs l) Y'' ∧ ∀ w ∈ F.normSphere, w ∈ F.tube (Vs 0) → w ∈ F.tube (Vs l) →
      (∃ R ∈ normalizedBlowup (Vs 0) (a l) ∩ normalizedBlowup (Vs l) (b l), w.IsCentredAt R) → ∃ R ∈ Y ∩ Y'', w.IsCentredAt R :=
    fun l => hs l l.isLt Y hr (dominatesSpace_refl Y)
  choose W hWr hWp using hW
  refine ⟨fun l => if l = 0 then Y else W l, fun l => ?_, fun l w hw h0 h1 hc => ?_⟩
  · dsimp only
    split_ifs with h
    · subst h; exact hr
    · exact hWr l
  · dsimp only
    rw [if_pos rfl]
    split_ifs with h
    · subst h
      obtain ⟨R, ⟨hR, -⟩, c⟩ := hWp 0 w hw h0 h1 hc
      exact ⟨R, ⟨hR, hR⟩, c⟩
    · exact hWp l w hw h0 h1 hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
