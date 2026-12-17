import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.InvariantOpenBlowupModel
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

variable (k : Type u) [CommRing k]

theorem principalAtCenterOfMonomialHullBlowup_of_modelProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hM3 : MonomialHullIsCoherentMonomial k)
    (hPQ : PullbackIsAdmissibleIdeal k) : PrincipalAtCenterOfMonomialHullBlowup k := by
  intro K _ _ _ j F I V J w hl hJ hwL hwV hps
  obtain ⟨R, hRV, -, cR, T, hTmono, hJT, hTv⟩ := hps
  obtain ⟨hW, hWv, hVv⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hl
  obtain ⟨hHQ, -⟩ := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k hM3 hPQ hl hJ
  obtain ⟨hJi, -, hJc⟩ := hPQ K j F _ V J hW hl.2.1 hJ
  obtain ⟨hchart, -, -, h3, -⟩ := hM3 K j F _ V (pullback F.X J) hW hl.2.1 (fun R hR => (hl.2.2.2.2 R hR).1) hJi hJc
  obtain ⟨-, -, -, -, -, hiff⟩ := hM.var hW
  have hwRW := (hiff w.R).2 ⟨hwV.1, hwV.2.1⟩
  obtain ⟨A, -, hRA, hAV⟩ := hl.2.1.2 R hRV
  have hwRV : w.R ∈ V := hAV (hV.chart_mem hWv (hAV.trans hl.2.1.1) hwRW.1 ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.le_of_mem_spec hRA).trans cR.1))
  have h1H : (1 : K) ∈ monomialHullPullback F J w.R := by
    obtain ⟨-, n, hn⟩ := hHQ.2.2 w.R hwRV hwRW.2
    rw [one_pow, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_isCoherentIdeal hVv hHQ.1 hwRV] at hn; exact hn
  obtain ⟨R', hR'N, cR'⟩ := NormalizedBlowupCalculus.exists_mem_normalizedBlowup_isCenteredAt hB hV hN hP hVv hHQ.1 w hRV cR hwRV h1H
  have hd : Dominates R' R := dominates_of_isCentredAt_normalizedBlowup hP hVv hRV cR hR'N cR'
  obtain ⟨R1, hR1, hd1⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW (hl.2.1.1 hRV)
  have hd1' : Dominates R' R1 := dominates_trans hd hd1
  have c1 : w.IsCentredAt R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates cR hd1
  have hlR' := hP.cen_loc cR'
  have ePR' : pullback F.X J R' = spanIn R' (J R1) := hI.pull_at F.var hR1 hlR' hd1'
  have ePR : pullback F.X J R = spanIn R (J R1) := hI.pull_at F.var hR1 (hP.cen_loc cR) hd1
  have eHR' : pullback V (monomialHullPullback F J) R' = spanIn R' (monomialHullPullback F J R) := hI.pull_at hVv hRV hlR' hd
  obtain ⟨g, hg⟩ := (hN.var hVv hHQ.1).2.2.1 R' hR'N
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
  have hgsp : g ∈ spanIn R' (monomialHullPullback F J R) := by rw [← eHR', hg]; exact subset_spanIn (Set.mem_singleton g)
  have hgv : w.v g ≤ idealNorm F.X J w := toFun_le_of_mem_spanIn cR' hHR hpos.le hHb g hgsp
  obtain ⟨S, hSf, hSR, ⟨f1, hf1, -⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal F.var hJ.1 hR1
  obtain ⟨⟨f0, hf0S, hf0v⟩, -⟩ := hP.norm (J := J) F.var hR1 c1 hSf ⟨f1, hf1⟩ hSR hS
  have hf0J : f0 ∈ J R1 := hS ▸ subset_spanIn hf0S
  have hJH : J R1 ⊆ spanIn R' (monomialHullPullback F J R) := fun f hf =>
    subset_spanIn ((h3 R hRV).2 (by rw [ePR]; exact subset_spanIn hf))
  have hf0g : f0 ∈ spanIn R' {g} := by rw [← hg, eHR']; exact hJH hf0J
  obtain ⟨a, haR, hfa⟩ := mem_spanIn_singleton_iff.1 hf0g
  have hgR : g ∈ w.R := cR'.1 (spanIn_subset_of_subset hHR hgsp)
  have hu : IsUnitIn R' a := isUnitIn_of_toFun_le cR' haR hgR hfa (by rw [← hf0v]; exact hgv) (by rw [← hf0v]; exact hpos)
  refine ⟨R', hR'N, cR', g, Set.Subset.antisymm ?_ ?_⟩
  · rw [ePR']; exact spanIn_subset_spanIn_of_subset (fun f hf => by rw [← hg, eHR']; exact hJH hf)
  · rw [ePR']
    apply spanIn_subset_spanIn_of_subset
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have ha0 : a ≠ 0 := hu.2.1
    have hx' : g = a⁻¹ * f0 := by rw [hfa]; field_simp
    rw [hx']
    have := Submodule.smul_mem (Submodule.span R' (J R1)) (⟨a⁻¹, hu.2.2⟩ : R') (subset_spanIn (R := R') hf0J)
    simp only [Subalgebra.smul_def, smul_eq_mul] at this
    exact this

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
