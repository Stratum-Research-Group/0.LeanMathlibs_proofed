import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ConstantOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullDomination
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullPullbackDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullDomination Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

variable (k : Type u) [CommRing k] {mm : ℕ} (t : Fin mm → k)

theorem isMonomiallyBoundedOn_of_normalizedBlowup_monomial_span (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) (hHD : MonomialHullContainedInDominatingSpan k t) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {j : ℕ} {F : EquivariantBoundaryVariety k K j} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) {I : IdealSheaf k K} {V : PointSpace k K} {m J : IdealSheaf k K} (hl : IsRegularInvariantOpenOfModel F I V) (hm : IsInvariantMonomialIdeal F V m)
    (hJ : F.IsAdmissibleIdeal F.X J) {w : LocalSeminorm k K} (hwX : w ∈ F.tube F.X) {R R' : Subalgebra k K} (hRV : R ∈ V) (cR : w.IsCentredAt R)
    (hR'N : R' ∈ normalizedBlowup V m) (cR' : w.IsCentredAt R') {N : Set K} (hNm : N ⊆ boundaryMonoid (pullback F.X F.π) R')
    (hJN : pullback F.X J R' ⊆ spanIn R' N) (hNv : ∀ n ∈ N, w.v n ≤ idealNorm F.X J w) : IsMonomiallyBoundedOn F V J w := by
  obtain ⟨hW, -, hVv⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hl
  obtain ⟨hHQ, hHM⟩ := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ hl hJ
  obtain ⟨hJi, -, hJc⟩ := hPQ K j F _ V J hW hl.2.1 hJ
  obtain ⟨hchart, -, -, h3, -⟩ := hM3 K j F _ V (pullback F.X J) hW hl.2.1 (fun R hR => (hl.2.2.2.2 R hR).1) hJi hJc
  have hd : Dominates R' R := dominates_of_isCentredAt_normalizedBlowup hP hVv hRV cR hR'N cR'
  obtain ⟨C, hC⟩ := (hl.2.2.2.2 R hRV).1
  have hJ0 : 0 ≤ idealNorm F.X J w := by
    obtain ⟨R0, hR0, c0⟩ := hwX.2.2
    exact (hP.norm_ops F.var hJ.1 hJ.1 ⟨R0, hR0, c0⟩).2.2.2.2.1
  have hHN : monomialHullPullback F J R ⊆ spanIn R' N := by
    show monomialHull (pullback F.X F.π) (pullback F.X J) R ⊆ _
    rw [hchart R hRV C hC]
    unfold monomialHullInChart
    refine (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_le hd.1).trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset ?_)
    refine Set.iUnion₂_subset fun f hf => ?_
    have hfR : f ∈ R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hVv hJi hRV hf
    exact hHD K j F hsc _ V m R R' C f N hW hl.2.1 (fun R0 h0 => (hl.2.2.2.2 R0 h0).1) hm.1 hm.2.2 hRV hC hR'N hd hfR
      hNm (hJN (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_pullback_of_dominates hd hf))
  have hNR' : N ⊆ R' := fun n hn => (hNm hn).1
  have hHb : ∀ h ∈ monomialHullPullback F J R, w.v h ≤ idealNorm F.X J w := fun h hh => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.toFun_le_of_mem_spanIn cR' hNR' hJ0 hNv h (hHN hh)
  obtain ⟨S, hSf, -, -, hS⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_finite_spanIn_eq_of_isCoherentIdeal hVv hHQ.1 hRV
  obtain ⟨T, hTG, hT⟩ := exists_finset_subset_inter_spanIn_eq hSf hS (hHM.2.2 R hRV)
  refine ⟨R, hRV, ⟨C⟩, cR, T, fun t ht => (hTG ht).2, ?_, fun t ht => hHb t (hTG (Finset.mem_coe.2 ht)).1⟩
  rw [← hT]; exact (h3 R hRV).2

theorem logBlowupDescent_of_hullDomination (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) (hHD : MonomialHullContainedInDominatingSpan k t) : MonomialBoundDescendsFromBlowup k t := by
  intro K _ _ _ j F hsc I V m J w hl hm hJ hwL hwV hps
  obtain ⟨R', hR'N, -, cR', N, hNm, hJN, hNv⟩ := hps
  obtain ⟨-, -, R, hRV, cR⟩ := hwV
  exact isMonomiallyBoundedOn_of_normalizedBlowup_monomial_span k t hV hN hP hM3 hPQ hHD hsc hl hm hJ hwL.1 hRV cR hR'N cR' hNm hJN
    (fun n hn => hNv n (Finset.mem_coe.1 hn))

theorem ballInclusion_of_hullDomination (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) (hHD : MonomialHullContainedInDominatingSpan k t) : MonomialBoundOfPrincipalHull k t := by
  intro K _ _ _ j F hsc Is It Vs Vt w T hs ht hwL hws hwt hTNormal cT hprin J hJ hps
  obtain ⟨Rt, hRt, -, cRt, N, hNm, hJN, hNv⟩ := hps
  obtain ⟨-, -, Rs, hRs, cRs⟩ := hws
  obtain ⟨hWs, -, hVsv⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hs
  obtain ⟨hWt, hWtv, -⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN ht
  obtain ⟨hHQ, hHM⟩ := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ hs ht.1
  have hd : Dominates T Rs := dominates_of_isCentredAt_normalizedBlowup hP hVsv hRs cRs hTNormal cT
  obtain ⟨R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hWs (hs.2.1.1 hRs)
  have hd1' : Dominates T R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.dominates_trans hd hd1
  have hlT := hP.cen_loc cT
  have hNv2 : IsNormalVariety (normalizedBlowup Vs (monomialHullPullback F It)) := (hN.var hVsv hHQ.1).1
  have hnorm : IsNormal T := NormalizedBlowupCalculus.isNormal_of_mem hB hV hNv2 hTNormal
  obtain ⟨g, hg⟩ := hprin
  have ePT : pullback F.X It T = spanIn T (It R1) := hI.pull_at F.var hR1 hlT hd1'
  obtain ⟨R'', hR''N, hdR''⟩ := hN.up F.var ht.1.1 hR1 hlT hnorm hd1' ⟨g, by rw [← ePT]; exact hg⟩
  have hdt : Dominates T Rt := by
    have := hP.cen_uniq hWtv hR''N (ht.2.1.1 hRt) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates cT hdR'') cRt
    rw [← this]; exact hdR''
  obtain ⟨O, hO, hOd⟩ := hP.cen_val w
  have hsep : ∀ R0 ∈ F.X, ∀ R0' ∈ F.X, Dominates T R0 → Dominates T R0' → R0 = R0' :=
    fun R0 h0 R0' h0' a b => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.eq_of_dominates_of_exists_valuationSubring F.var ⟨O, hO, hOd T cT⟩ h0 h0' a b
  have hRtX : ∃ R0 ∈ F.X, Dominates Rt R0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hWt (ht.2.1.1 hRt)
  have hNm' : (↑N : Set K) ⊆ boundaryMonoid (pullback F.X F.π) T := by
    intro n hn
    obtain ⟨hnR, hn0, hrad⟩ := hNm hn
    exact ⟨hdt.1 hnR, hn0, (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_spanIn_pullback hsep hdt hRtX).trans
      (spanIn_subset_radical_of_subset (hdt.1 hnR) fun x hx => mem_radical_of_le hdt.1 (hrad hx))⟩
  have hJN' : pullback F.X J T ⊆ spanIn T ↑N :=
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_spanIn_pullback hsep hdt hRtX).trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset (hJN.trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_le hdt.1)))
  exact isMonomiallyBoundedOn_of_normalizedBlowup_monomial_span k t hV hN hP hM3 hPQ hHD hsc hs hHM hJ hwL.1 hRs cRs hTNormal cT hNm' hJN'
    (fun n hn => hNv n (Finset.mem_coe.1 hn))

theorem hullOn_subset_spanIn_of_dominates (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) (hHD : MonomialHullContainedInDominatingSpan k t)
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) {I : IdealSheaf k K} {V : PointSpace k K}
    {m J : IdealSheaf k K} (hl : IsRegularInvariantOpenOfModel F I V) (hm : IsInvariantMonomialIdeal F V m) (hJ : F.IsAdmissibleIdeal F.X J) {R R' : Subalgebra k K} (hRV : R ∈ V)
    (hR'N : R' ∈ normalizedBlowup V m) (hd : Dominates R' R) {N : Set K} (hNm : N ⊆ boundaryMonoid (pullback F.X F.π) R')
    (hJN : pullback F.X J R ⊆ spanIn R' N) : monomialHullPullback F J R ⊆ spanIn R' N := by
  obtain ⟨hW, -, hVv⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hl
  obtain ⟨hJi, -, hJc⟩ := hPQ K j F _ V J hW hl.2.1 hJ
  obtain ⟨hchart, -, -, -, -⟩ := hM3 K j F _ V (pullback F.X J) hW hl.2.1 (fun R hR => (hl.2.2.2.2 R hR).1) hJi hJc
  obtain ⟨C, hC⟩ := (hl.2.2.2.2 R hRV).1
  show monomialHull (pullback F.X F.π) (pullback F.X J) R ⊆ _
  rw [hchart R hRV C hC]
  unfold monomialHullInChart
  refine (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_le hd.1).trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset ?_)
  refine Set.iUnion₂_subset fun f hf => ?_
  exact hHD K j F hsc _ V m R R' C f N hW hl.2.1 (fun R0 h0 => (hl.2.2.2.2 R0 h0).1) hm.1 hm.2.2 hRV hC hR'N hd
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hVv hJi hRV hf) hNm (hJN hf)

theorem principalCentersDominate_of_monomialHullContainedInDominatingSpan (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) (hHD : MonomialHullContainedInDominatingSpan k t) : PrincipalCentersDominate k t := by
  intro K _ _ _ j F hsc Is It Is1 It1 Vs Vt hs ht hIs1 hos hIt1 hot w hwL hws hwt Ts Tt Ss St hTs cTs pTs hTt cTt pTt
    hSs cSs pSs hSt cSt pSt
  obtain ⟨-, -, Rs, hRs, cRs⟩ := hws
  obtain ⟨-, -, Rt, hRt, cRt⟩ := hwt
  obtain ⟨hWs, -, hVsv⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hs
  obtain ⟨hWt, -, hVtv⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN ht
  have hHt := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ hs ht.1
  have hHs := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ ht hs.1
  have hHt1 := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ hs hIt1
  have hHs1 := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ ht hIs1
  have hH1s := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ hs hIs1
  have vTt : IsNormalVariety (normalizedBlowup Vt (monomialHullPullback F Is)) := (hN.var hVtv hHs.1.1).1
  have vSs : IsNormalVariety (normalizedBlowup Vs (monomialHullPullback F It1)) := (hN.var hVsv hHt1.1.1).1
  have nTt : IsNormal Tt := NormalizedBlowupCalculus.isNormal_of_mem hB hV vTt hTt
  have nSs : IsNormal Ss := NormalizedBlowupCalculus.isNormal_of_mem hB hV vSs hSs
  have dTtRt := dominates_of_isCentredAt_normalizedBlowup hP hVtv hRt cRt hTt cTt
  have dSsRs := dominates_of_isCentredAt_normalizedBlowup hP hVsv hRs cRs hSs cSs
  obtain ⟨R1, hR1, dRs1⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hWs (hs.2.1.1 hRs)
  obtain ⟨R1t, hR1t, dRt1⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hWt (ht.2.1.1 hRt)
  have dTt1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.dominates_trans dTtRt dRt1
  have dSs1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.dominates_trans dSsRs dRs1
  have dTtRs : Dominates Tt Rs := by
    refine dominates_of_spanIn_eq_singleton k hN hP F.var hs.1.1 hR1t cTt nTt dTt1 ?_ (hs.2.1.1 hRs) cRs
    obtain ⟨g, hg⟩ := pTt
    exact ⟨g, by rw [← hI.pull_at F.var hR1t (hP.cen_loc cTt) dTt1]; exact hg⟩
  have dSsTt : Dominates Ss Tt := by
    refine dominates_of_spanIn_eq_singleton k hN hP F.var hIt1.1 hR1 cSs nSs dSs1 ?_ (hot.1 hTt) cTt
    obtain ⟨g, hg⟩ := pSs
    exact ⟨g, by rw [← hI.pull_at F.var hR1 (hP.cen_loc cSs) dSs1]; exact hg⟩
  have dSsRt := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.dominates_trans dSsTt dTtRt
  have hRsX : ∃ R0 ∈ F.X, Dominates Rs R0 := ⟨R1, hR1, dRs1⟩
  have hRtX : ∃ R0 ∈ F.X, Dominates Rt R0 := ⟨R1t, hR1t, dRt1⟩
  obtain ⟨g0, hg0⟩ := (hN.var F.var ht.1.1).2.2.1 Rt (ht.2.1.1 hRt)
  have pItSs : pullback F.X It Ss = spanIn Ss {g0} := pullback_eq_spanIn_singleton_of_dominates k hP cSs hRtX dSsRt hg0
  have mg0 : g0 ∈ boundaryMonoid (pullback F.X F.π) Ss := mem_boundaryMonoid_of_pullback_eq_spanIn_singleton k hI ht.1 hR1t (hP.cen_loc cSs) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.dominates_trans dSsRt dRt1) pItSs
  have hA0 : monomialHullPullback F It Rs ⊆ spanIn Ss {g0} :=
    hullOn_subset_spanIn_of_dominates k t hV hN hM3 hPQ hHD hsc hs hHt1.2 ht.1 hRs hSs dSsRs (Set.singleton_subset_iff.2 mg0)
      (fun f hf => by rw [← pItSs]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_pullback_of_dominates dSsRs hf)
  have prHt : ∃ g, spanIn Ss (monomialHullPullback F It Rs) = spanIn Ss {g} := by
    refine ⟨g0, Set.Subset.antisymm (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset hA0) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset ?_)⟩
    refine Set.singleton_subset_iff.2 ?_
    have hg0S : g0 ∈ pullback F.X It Ss := by rw [pItSs]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_spanIn (Set.mem_singleton g0)
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_mono (pullback_subset_monomialHullPullback k hV hN hM3 hPQ hs ht.1 hRs) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_spanIn_pullback (eq_of_dominates_of_isCentredAt k hP cSs) dSsRs hRsX hg0S)
  have dSsTs : Dominates Ss Ts := dominates_of_spanIn_eq_singleton k hN hP hVsv hHt.1.1 hRs cSs nSs dSsRs prHt hTs cTs
  obtain ⟨g, hg⟩ := (hN.var F.var hIs1.1).2.2.1 Ts (hos.1 hTs)
  have dTsRs := dominates_of_isCentredAt_normalizedBlowup hP hVsv hRs cRs hTs cTs
  have pIs1Ss : pullback F.X Is1 Ss = spanIn Ss {g} := pullback_eq_spanIn_singleton_of_dominates k hP cSs ⟨R1, hR1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.dominates_trans dTsRs dRs1⟩ dSsTs hg
  have mg : g ∈ boundaryMonoid (pullback F.X F.π) Ss := mem_boundaryMonoid_of_pullback_eq_spanIn_singleton k hI hIs1 hR1 (hP.cen_loc cSs) dSs1 pIs1Ss
  have hA : monomialHullPullback F Is1 Rs ⊆ spanIn Ss {g} :=
    hullOn_subset_spanIn_of_dominates k t hV hN hM3 hPQ hHD hsc hs hHt1.2 hIs1 hRs hSs dSsRs (Set.singleton_subset_iff.2 mg)
      (fun f hf => by rw [← pIs1Ss]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_pullback_of_dominates dSsRs hf)
  have hNm : monomialHullPullback F Is1 Rs ∩ boundaryMonoid (pullback F.X F.π) Rs ⊆ boundaryMonoid (pullback F.X F.π) Tt :=
    fun x hx => boundaryMonoid_subset_of_dominates k hP cTt dTtRs hRsX hx.2
  have hB' : pullback F.X Is1 Rt ⊆ spanIn Tt (monomialHullPullback F Is1 Rs ∩ boundaryMonoid (pullback F.X F.π) Rs) := by
    intro f hf
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_spanIn_pullback (eq_of_dominates_of_isCentredAt k hP cTt) dTtRs hRsX (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_pullback_of_dominates dTtRt hf)
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_mono (pullback_subset_monomialHullPullback k hV hN hM3 hPQ hs hIs1 hRs) h1
    rw [hH1s.2.2.2 Rs hRs] at h2
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_le dTtRs.1) h2
  have hC := hullOn_subset_spanIn_of_dominates k t hV hN hM3 hPQ hHD hsc ht hHs.2 hIs1 hRt hTt dTtRt hNm hB'
  have hD : monomialHullPullback F Is1 Rt ⊆ spanIn Ss {g} :=
    hC.trans ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_le dSsTt.1).trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset fun x hx => hA hx.1))
  have prE : ∃ g', spanIn Ss (monomialHullPullback F Is1 Rt) = spanIn Ss {g'} := by
    refine ⟨g, Set.Subset.antisymm (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset hD) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset ?_)⟩
    refine Set.singleton_subset_iff.2 ?_
    have hgS : g ∈ pullback F.X Is1 Ss := by rw [pIs1Ss]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_spanIn (Set.mem_singleton g)
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_mono (pullback_subset_monomialHullPullback k hV hN hM3 hPQ ht hIs1 hRt) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_spanIn_pullback (eq_of_dominates_of_isCentredAt k hP cSs) dSsRt hRtX hgS)
  exact dominates_of_spanIn_eq_singleton k hN hP hVtv hHs1.1.1 hRt cSs nSs dSsRt prE hSt cSt

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
