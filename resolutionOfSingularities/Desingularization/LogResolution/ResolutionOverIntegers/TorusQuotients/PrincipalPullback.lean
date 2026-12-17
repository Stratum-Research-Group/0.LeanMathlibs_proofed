import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.InvariantOpenBlowupModel
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isPrincipalAt_pullback_of_dominates (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) [FaithfulSMul k K] {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K}
    {R0 R2 R3 : Subalgebra k K} {w : LocalSeminorm k K} (hR0 : R0 ∈ X) (hd2 : Dominates R2 R0) (hd3 : Dominates R3 R2)
    (c2 : w.IsCentredAt R2) (c3 : w.IsCentredAt R3) (hp : IsPrincipalAt (pullback X J) R2) : IsPrincipalAt (pullback X J) R3 := by
  obtain ⟨g, hg⟩ := hp
  have e2 : pullback X J R2 = spanIn R2 (J R0) := hI.pull_at hX hR0 (hP.cen_loc c2) hd2
  have e3 : pullback X J R3 = spanIn R3 (J R0) := hI.pull_at hX hR0 (hP.cen_loc c3) (dominates_trans hd3 hd2)
  refine ⟨g, Set.Subset.antisymm ?_ ?_⟩
  · rw [e3]
    apply spanIn_subset_spanIn_of_subset
    intro f hf
    have h2 : f ∈ spanIn R2 {g} := by
      rw [← hg, e2]
      exact subset_spanIn hf
    exact spanIn_subset_spanIn_of_le hd3.1 h2
  · rw [e3]
    apply spanIn_subset_spanIn_of_subset
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have h2 : g ∈ spanIn R2 (J R0) := by
      rw [← e2, hg]
      exact subset_spanIn (Set.mem_singleton g)
    exact spanIn_subset_spanIn_of_le hd3.1 h2

theorem subset_boundaryMonoid_pullback_le_spanIn_of_dominates (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {J : IdealSheaf k K} {w : LocalSeminorm k K}
    {R0 R R1 : Subalgebra k K} (hR0 : R0 ∈ F.X) (hd : Dominates R R0) (hd1 : Dominates R1 R) (c : w.IsCentredAt R)
    (c1 : w.IsCentredAt R1) (hπ : ∃ g, pullback F.X F.π R = spanIn R {g}) {T : Finset K}
    (hT : (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R) (hJT : pullback F.X J R ⊆ spanIn R ↑T) :
    (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R1 ∧ pullback F.X J R1 ⊆ spanIn R1 ↑T := by
  have e : ∀ I : IdealSheaf k K, pullback F.X I R = spanIn R (I R0) :=
    fun I => hI.pull_at F.var hR0 (hP.cen_loc c) hd
  have e1 : ∀ I : IdealSheaf k K, pullback F.X I R1 = spanIn R1 (I R0) :=
    fun I => hI.pull_at F.var hR0 (hP.cen_loc c1) (dominates_trans hd1 hd)
  obtain ⟨g, hg⟩ := hπ
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨hmR, hm0, hrad⟩ := hT hm
    refine ⟨hd1.1 hmR, hm0, ?_⟩
    have hgR : g ∈ radicalIn R {m} := hrad (by rw [hg]; exact subset_spanIn (Set.mem_singleton g))
    rw [e1]
    refine le_trans (spanIn_subset_spanIn_of_subset fun f hf => ?_) (spanIn_subset_radicalIn_of_le hd1.1 hgR)
    have h2 : f ∈ spanIn R {g} := by
      rw [← hg, e]
      exact subset_spanIn hf
    exact spanIn_subset_spanIn_of_le hd1.1 h2
  · rw [e1]
    apply spanIn_subset_spanIn_of_subset
    intro f hf
    have h2 : f ∈ spanIn R ↑T := hJT (by rw [e]; exact subset_spanIn hf)
    exact spanIn_subset_spanIn_of_le hd1.1 h2

theorem exists_isCentredAt_normalizedBlowup_dominates (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {m : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} (hW : F.IsBlowupModel W)
    (hVo : IsOpenSubspace V W) (hm : IsCoherentIdeal V m) (hmc : IsCosupportedIn V m (pullback F.X F.π)) (hw : w ∈ F.tube F.X) (hR : R ∈ V)
    (c : w.IsCentredAt R) : ∃ R' ∈ normalizedBlowup V m, w.IsCentredAt R' ∧ Dominates R' R := by
  obtain ⟨hWv, -, -, -, -, hiff⟩ := hM.var hW
  have hVv : IsNormalVariety V := hV.openVar K V W hWv hVo ⟨R, hR⟩
  have hwRW := (hiff w.R).2 ⟨hw.1, hw.2.1⟩
  obtain ⟨A, -, hRA, hAV⟩ := hVo.2 R hR
  have hwRV : w.R ∈ V :=
    hAV (hV.chart_mem hWv (hAV.trans hVo.1) hwRW.1 ((le_of_mem_spec hRA).trans c.1))
  have h1 : (1 : K) ∈ m w.R := by
    obtain ⟨-, n, hn⟩ := hmc w.R hwRV hwRW.2
    rw [one_pow, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_isCoherentIdeal hVv hm hwRV] at hn
    exact hn
  obtain ⟨R', hR'N, cR'⟩ := NormalizedBlowupCalculus.exists_mem_normalizedBlowup_isCenteredAt hB hV hN hP hVv hm w hR c hwRV h1
  exact ⟨R', hR'N, cR', dominates_of_isCentredAt_normalizedBlowup hP hVv hR c hR'N cR'⟩

theorem isPrincipalAt_pullback_of_monomialHullPullback_eq_span (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j}
    {I J : IdealSheaf k K} {V : PointSpace k K} {w : LocalSeminorm k K} (hl : IsRegularInvariantOpenOfModel F I V) (hJ : F.IsAdmissibleIdeal F.X J) (hwL : w ∈ F.normSphere)
    {R R' : Subalgebra k K} (hRV : R ∈ V) (cR : w.IsCentredAt R) {T : Finset K}
    (hTmono : (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R) (hJT : pullback F.X J R ⊆ spanIn R ↑T)
    (hTv : ∀ m ∈ T, w.v m ≤ idealNorm F.X J w) (cR' : w.IsCentredAt R') (hd : Dominates R' R) {g : K}
    (hg : pullback V (monomialHullPullback F J) R' = spanIn R' {g}) : IsPrincipalAt (pullback F.X J) R' := by
  obtain ⟨hW, hWv, hVv⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hl
  obtain ⟨hHQ, -⟩ := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ hl hJ
  obtain ⟨hJi, -, hJc⟩ := hPQ K j F _ V J hW hl.2.1 hJ
  obtain ⟨hchart, -, -, h3, -⟩ :=
    hM3 K j F _ V (pullback F.X J) hW hl.2.1 (fun R hR => (hl.2.2.2.2 R hR).1) hJi hJc
  obtain ⟨R1, hR1, hd1⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW (hl.2.1.1 hRV)
  have hd1' : Dominates R' R1 := dominates_trans hd hd1
  have c1 : w.IsCentredAt R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates cR hd1
  have hlR' := hP.cen_loc cR'
  have ePR' : pullback F.X J R' = spanIn R' (J R1) := hI.pull_at F.var hR1 hlR' hd1'
  have ePR : pullback F.X J R = spanIn R (J R1) := hI.pull_at F.var hR1 (hP.cen_loc cR) hd1
  have eHR' : pullback V (monomialHullPullback F J) R' = spanIn R' (monomialHullPullback F J R) := hI.pull_at hVv hRV hlR' hd
  obtain ⟨C, hC⟩ := (hl.2.2.2.2 R hRV).1
  have hHullSubsetSpan : monomialHullPullback F J R ⊆ spanIn R ↑T := by
    show monomialHull (pullback F.X F.π) (pullback F.X J) R ⊆ _
    rw [hchart R hRV C hC]
    exact monomialHullInChart_subset_spanIn C hC hTmono hJT
  have hpos : 0 < idealNorm F.X J w :=
    hM.pos (hM.self F).1 (isOpenSubspace_self F.var) hJ.1 hJ.2.2 hwL.1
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
  have hu : IsUnitIn R' a :=
    isUnitIn_of_toFun_le cR' haR hgR hfa (by rw [← hf0v]; exact hgv) (by rw [← hf0v]; exact hpos)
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
    have hmem := Submodule.smul_mem (Submodule.span R' (J R1)) (⟨a⁻¹, hu.2.2⟩ : R')
      (subset_spanIn (R := R') hf0J)
    simp only [Subalgebra.smul_def, smul_eq_mul] at hmem
    exact hmem

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness
