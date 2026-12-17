import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialConditionOnBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullBlowupPrincipality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
universe u

variable {k : Type u} [CommRing k]

theorem exists_isCenteredAt_mem_blowup_of_mem_tube (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k) {K : Type u} [Field K]
    [Algebra k K] [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} (hW : F.IsBlowupModel W)
    (hVo : IsOpenSubspace V W) {m : IdealSheaf k K} (hm : IsCoherentIdeal V m) (hmc : IsCosupportedIn V m (pullback F.X F.π)) {w : LocalSeminorm k K}
    (hwT : w ∈ F.tube V) : ∃ R' ∈ normalizedBlowup V m, w.IsCentredAt R' := by
  obtain ⟨hWv, -, -, -, -, hiff⟩ := hM.var hW
  have hwRW := (hiff w.R).2 ⟨hwT.1, hwT.2.1⟩
  obtain ⟨R, hRV, cR⟩ := hwT.2.2
  have hVv : IsNormalVariety V := hV.openVar K V _ hWv hVo ⟨R, hRV⟩
  obtain ⟨A, -, hRA, hAV⟩ := hVo.2 R hRV
  have hwRV : w.R ∈ V := hAV (hV.chart_mem hWv (hAV.trans hVo.1) hwRW.1 ((le_of_mem_spec hRA).trans cR.1))
  have h1 : (1 : K) ∈ m w.R := by
    obtain ⟨-, n, hn⟩ := hmc w.R hwRV hwRW.2
    rw [one_pow, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_isCoherentIdeal hVv hm hwRV] at hn
    exact hn
  exact NormalizedBlowupCalculus.exists_mem_normalizedBlowup_isCenteredAt hB hV hN hP hVv hm w hRV cR hwRV h1

theorem principal_pullback_of_principal_pullback_hull (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J)
    {w : LocalSeminorm k K} (hwL : w ∈ F.normSphere) (hps : IsMonomiallyBoundedOn F V J w) {R' : Subalgebra k K} (cR' : w.IsCentredAt R')
    (hdom : ∃ R ∈ V, Dominates R' R) (hprin : IsPrincipalAt (pullback V (monomialHullPullback F J)) R') :
    IsPrincipalAt (pullback F.X J) R' := by
  obtain ⟨R, hRV, -, cR, T, hTmono, hJT, hTv⟩ := hps
  obtain ⟨hW, hWv, hVv⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hl
  obtain ⟨hHQ, -⟩ := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ hl hJ
  obtain ⟨hJi, -, hJc⟩ := hPQ K j F _ V J hW hl.2.1 hJ
  obtain ⟨hchart, -, -, h3, -⟩ := hM3 K j F _ V (pullback F.X J) hW hl.2.1 (fun R hR => (hl.2.2.2.2 R hR).1) hJi hJc
  have hd : Dominates R' R := by
    obtain ⟨R0, hR0, hd0⟩ := hdom
    have := hP.cen_uniq hVv hR0 hRV (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates cR' hd0) cR
    subst this
    exact hd0
  obtain ⟨R1, hR1, hd1⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW (hl.2.1.1 hRV)
  have hd1' : Dominates R' R1 := dominates_trans hd hd1
  have c1 : w.IsCentredAt R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates cR hd1
  have hlR' := hP.cen_loc cR'
  have ePR' : pullback F.X J R' = spanIn R' (J R1) := hI.pull_at F.var hR1 hlR' hd1'
  have ePR : pullback F.X J R = spanIn R (J R1) := hI.pull_at F.var hR1 (hP.cen_loc cR) hd1
  have eHR' : pullback V (monomialHullPullback F J) R' = spanIn R' (monomialHullPullback F J R) := hI.pull_at hVv hRV hlR' hd
  obtain ⟨g, hg⟩ := hprin
  obtain ⟨C, hC⟩ := (hl.2.2.2.2 R hRV).1
  have hHullSubsetSpan : monomialHullPullback F J R ⊆ spanIn R ↑T := by
    show monomialHull (pullback F.X F.π) (pullback F.X J) R ⊆ _
    rw [hchart R hRV C hC]
    exact monomialHullInChart_subset_spanIn C hC hTmono hJT
  have hpos : 0 < idealNorm F.X J w := hM.pos (hM.self F).1 (isOpenSubspace_self F.var) hJ.1 hJ.2.2 hwL.1
  have hTR : (↑T : Set K) ⊆ R := fun t ht => (hTmono ht).1
  have hHb : ∀ h ∈ monomialHullPullback F J R, w.v h ≤ idealNorm F.X J w := fun h hh =>
    toFun_le_of_mem_spanIn cR hTR hpos.le (fun m hm => hTv m (Finset.mem_coe.1 hm)) h (hHullSubsetSpan hh)
  have hHR : monomialHullPullback F J R ⊆ R' := fun h hh => hd.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hVv hHQ.1 hRV hh)
  have hgsp : g ∈ spanIn R' (monomialHullPullback F J R) := by
    rw [← eHR', hg]
    exact subset_spanIn (Set.mem_singleton g)
  have hgv : w.v g ≤ idealNorm F.X J w := toFun_le_of_mem_spanIn cR' hHR hpos.le hHb g hgsp
  obtain ⟨S, hSf, hSR, ⟨f1, hf1, -⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal F.var hJ.1 hR1
  obtain ⟨⟨f0, hf0S, hf0v⟩, -⟩ := hP.norm (J := J) F.var hR1 c1 hSf ⟨f1, hf1⟩ hSR hS
  have hf0J : f0 ∈ J R1 := hS ▸ subset_spanIn hf0S
  have hJH : J R1 ⊆ spanIn R' (monomialHullPullback F J R) := fun f hf =>
    subset_spanIn ((h3 R hRV).2 (by rw [ePR]; exact subset_spanIn hf))
  have hf0g : f0 ∈ spanIn R' {g} := by
    rw [← hg, eHR']
    exact hJH hf0J
  obtain ⟨a, haR, hfa⟩ := mem_spanIn_singleton_iff.1 hf0g
  have hgR : g ∈ w.R := cR'.1 (spanIn_subset_of_subset hHR hgsp)
  have hu : IsUnitIn R' a := isUnitIn_of_toFun_le cR' haR hgR hfa (by rw [← hf0v]; exact hgv) (by rw [← hf0v]; exact hpos)
  refine ⟨g, Set.Subset.antisymm ?_ ?_⟩
  · rw [ePR']
    exact spanIn_subset_spanIn_of_subset (fun f hf => by rw [← hg, eHR']; exact hJH hf)
  · rw [ePR']
    apply spanIn_subset_spanIn_of_subset
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have ha0 : a ≠ 0 := hu.2.1
    have hx' : g = a⁻¹ * f0 := by
      rw [hfa]
      field_simp
    rw [hx']
    have := Submodule.smul_mem (Submodule.span R' (J R1)) (⟨a⁻¹, hu.2.2⟩ : R') (subset_spanIn (R := R') hf0J)
    simp only [Subalgebra.smul_def, smul_eq_mul] at this
    exact this

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts
