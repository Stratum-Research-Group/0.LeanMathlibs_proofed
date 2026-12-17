import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem idealNorm_pullback_eq_apply_generator (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ) [FaithfulSMul Λ K] {F : EquivariantBoundaryVariety Λ K 0}
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s : StableModel F} {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J)
    (hPS : ∀ w : NormSphere F, IsMonomiallyBoundedAt s J w) {V1 V2 : PointSpace Λ K} (hV1 : F.IsBlowupModel V1) (hV2 : F.IsBlowupModel V2)
    (hO21 : LiesOver V2 V1) (hsnc1 : ∀ R ∈ V1, IsSncAt (pullback F.X F.π) R)
    (hO1s : ∀ R1 ∈ V1, ∃ R ∈ normalizedBlowup F.X s.1, Dominates R1 R) {Mh : IdealSheaf Λ K} (hMhI : IsCoherentIdeal V1 Mh)
    (hIQ1 : IsCoherentIdeal V1 (pullback F.X J)) (hJM : ∀ R ∈ V1, pullback F.X J R ⊆ Mh R)
    (hMh : ∀ R ∈ V1, ∀ C : LogCoordinates R (pullback F.X F.π R), IsPositiveOrthant C → Mh R = monomialHullInChart R C.boundaryEquation (pullback F.X J R))
    {R2 : Subalgebra Λ K} (hR2 : R2 ∈ V2) (hZ : (1 : K) ∉ pullback F.X F.π R2) {g : K}
    (hg : pullback V1 Mh R2 = spanIn R2 {g}) (hgR : g ∈ R2) :
    ∀ w ∈ F.tube {R2}, idealNorm V2 (pullback F.X J) w ^ 1 = w.v g := by
  intro w hw
  obtain ⟨hwR, hw1, R', hR', hc2⟩ := hw
  rw [Set.mem_singleton_iff] at hR'
  rw [hR'] at hc2
  have hwV2 : w ∈ F.tube V2 := ⟨hwR, hw1, R2, hR2, hc2⟩
  obtain ⟨hV2V, -, hV2M, hV2π, hV2T, -⟩ := hM.var hV2
  obtain ⟨hV1V, -, hV1M, -, -, -⟩ := hM.var hV1
  have hwX : w ∈ F.tube F.X := hV2T ▸ hwV2
  rw [pow_one]
  have ha : idealNorm V2 (pullback V1 Mh) w = w.v g := by
    obtain ⟨⟨g', hg', he⟩, -⟩ := hP.norm (J := pullback V1 Mh) hV2V hR2 hc2 (Set.finite_singleton g)
      (Set.singleton_nonempty g) (Set.singleton_subset_iff.2 hgR) hg
    rw [he, Set.mem_singleton_iff.1 hg']
  have hb : idealNorm V2 (pullback V1 Mh) w = idealNorm V1 Mh w := hP.norm_pull hV1V hV2V hO21 hMhI ⟨R2, hR2, hc2⟩
  have hc : idealNorm V2 (pullback F.X J) w = idealNorm F.X J w := hP.norm_pull F.var hV2V hV2M.1 hJ.1 ⟨R2, hR2, hc2⟩
  rw [hc, ← ha, hb]
  obtain ⟨R1, ⟨hR1, hc1⟩, -⟩ := hM.centre hV1 hwX
  have hd1 : idealNorm V1 (pullback F.X J) w = idealNorm F.X J w := hP.norm_pull F.var hV1V hV1M.1 hJ.1 ⟨R1, hR1, hc1⟩
  apply le_antisymm
  · rw [← hd1]; exact idealNorm_mono hP hV1V hIQ1 hMhI hR1 hc1 (hJM R1 hR1)
  have hIπ2 : IsCoherentIdeal V2 (pullback F.X F.π) := hV2π.1
  have ha2 : idealNorm V2 (pullback F.X F.π) w = idealNorm F.X F.π w := hP.norm_pull F.var hV2V hV2M.1 F.idl ⟨R2, hR2, hc2⟩
  have ha0 : 0 < idealNorm F.X F.π w := ha2 ▸ hM.pos hV2 (isOpenSubspace_self hV2V) hIπ2 (isCosupportedIn_self hV2V hIπ2) hwV2
  have ha1 : idealNorm F.X F.π w < 1 := by
    have h := hP.norm_ops hV2V hIπ2 hIπ2 ⟨R2, hR2, hc2⟩
    have hle := h.2.2.2.2.2.1
    have hne : idealNorm V2 (pullback F.X F.π) w ≠ 1 := fun e => hZ ((h.2.2.2.2.2.2 R2 hR2 hc2).1 e)
    rw [← ha2]; exact lt_of_le_of_ne hle hne
  have hlog : Real.log (idealNorm F.X F.π w) < 0 := Real.log_neg ha0 ha1
  set t := -1 / Real.log (idealNorm F.X F.π w) with ht_def
  have ht : 0 < t := div_pos_of_neg_of_neg (by norm_num) hlog
  obtain ⟨w', ⟨hwR', hwv'⟩, hcen', hnorm'⟩ := hP.pow w t ht
  obtain ⟨R0, hR0, hc0⟩ := hwX.2.2
  have hL : w' ∈ F.normSphere := by
    refine ⟨⟨by rw [hwR']; exact hwX.1, by rw [hwR']; exact hwX.2.1, R0, hR0, (hcen' R0).2 hc0⟩, ?_⟩
    rw [hnorm' F.X F.π F.var F.idl, Real.rpow_def_of_pos ha0]
    congr 1
    rw [ht_def]; field_simp
    rw [div_self hlog.ne]
  obtain ⟨Rs, ⟨hRs, -⟩, hcR, T, hTmono, hJT, hTv⟩ := hPS ⟨w', hL⟩
  have hcRw : w.IsCentredAt Rs := (hcen' Rs).1 hcR
  obtain ⟨Rs', hRs', hdRs'⟩ := hO1s R1 hR1
  have hWs : F.IsBlowupModel (normalizedBlowup F.X s.1) := ⟨s.1, s.2, rfl⟩
  have hWsV := (hM.var hWs).1
  have hRsR : Rs' = Rs := hP.cen_uniq hWsV hRs' hRs (isCentredAt_of_dominates hc1 hdRs') hcRw
  rw [hRsR] at hdRs'
  have hJ0 : 0 ≤ idealNorm F.X J w := (hP.norm_ops F.var hJ.1 hJ.1 ⟨R0, hR0, hc0⟩).2.2.2.2.1
  have hTw : ∀ m ∈ (↑T : Set K), w.v m ≤ idealNorm F.X J w := by
    intro m hm
    have := hTv m (Finset.mem_coe.1 hm)
    rw [hwv' m, hnorm' F.X J F.var hJ.1] at this
    exact (Real.rpow_le_rpow_iff (w.nonneg m) hJ0 ht).1 this
  have hsep1 := eq_of_dominates_of_isBlowupModel hM hP hV1 hR1
  have hoverRs := exists_dominates_mem_space_of_isBlowupModel hM hWs hRs
  obtain ⟨h, hh⟩ := exists_pullback_eq_spanIn_singleton hM hP hπ hWs hRs
  have hTmono1 : (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R1 := by
    intro m hm
    obtain ⟨hmR, hm0, hrad⟩ := hTmono hm
    refine ⟨hdRs'.1 hmR, hm0, ?_⟩
    have h1 : pullback F.X F.π R1 ⊆ spanIn R1 (pullback F.X F.π Rs) := pullback_subset_spanIn_pullback hsep1 hdRs' hoverRs
    rw [hh] at h1 hrad
    have hhm : h ∈ radicalIn Rs {m} := hrad (subset_spanIn (Set.mem_singleton h))
    exact le_trans h1 (le_trans (spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le hdRs'.1)) (spanIn_subset_radicalIn_of_le hdRs'.1 hhm))
  have hJ1 : pullback F.X J R1 ⊆ spanIn R1 ↑T :=
    le_trans (pullback_subset_spanIn_pullback hsep1 hdRs' hoverRs) (spanIn_subset_spanIn_of_subset (le_trans hJT (spanIn_subset_spanIn_of_le hdRs'.1)))
  obtain ⟨C, hC⟩ := hsnc1 R1 hR1
  have hMT : Mh R1 ⊆ spanIn R1 ↑T := by
    rw [hMh R1 hR1 C hC]; exact monomialHullInChart_subset_spanIn C hC hTmono1 hJ1
  obtain ⟨S, hSf, hSR, ⟨f0, hf0, _⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hV1V hMhI hR1
  obtain ⟨⟨g0, hg0S, hg0⟩, -⟩ := hP.norm (J := Mh) hV1V hR1 hc1 hSf ⟨f0, hf0⟩ hSR hS
  rw [hg0]
  exact toFun_le_of_mem_spanIn hc1 (fun m hm => (hTmono1 hm).1) hJ0 hTw g0 (hMT (hS ▸ subset_spanIn hg0S))

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
