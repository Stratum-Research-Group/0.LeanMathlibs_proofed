import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemAppend
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

theorem isPartRegularSystemOfParameters_cons {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (a0 : R) (b : Fin k → R)
    [IsLocalRing (R ⧸ Ideal.span {a0})] (h0 : a0 ∈ maximalIdeal R)
    (h0' : a0 ∉ maximalIdeal R ^ 2)
    (hb : IsPartRegularSystemOfParameters (fun j => Ideal.Quotient.mk (Ideal.span {a0}) (b j))) :
    IsPartRegularSystemOfParameters (Fin.cons a0 b : Fin (k + 1) → R) := by
  refine ⟨fun i => Fin.cases (by simpa using h0)
    (fun j => by simpa using (mk_mem_maximalIdeal_iff _).mp (hb.1 j)) i, fun c hc => ?_⟩
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have hd : ∀ j : Fin k, c j.succ ∈ maximalIdeal R := by
    intro j
    rw [← mk_mem_maximalIdeal_iff (I := Ideal.span {a0})]
    refine hb.2 (fun j : Fin k => Ideal.Quotient.mk (Ideal.span {a0}) (c j.succ)) ?_ j
    have e : (∑ j, Ideal.Quotient.mk (Ideal.span {a0}) (c j.succ) *
        Ideal.Quotient.mk (Ideal.span {a0}) (b j)) =
        Ideal.Quotient.mk (Ideal.span {a0}) (∑ j, c j.succ * b j) := by
      simp only [map_sum, map_mul]
    rw [e, mk_mem_maximalIdeal_sq_iff]
    have e2 : (∑ j, c j.succ * b j) = (c 0 * a0 + ∑ j, c j.succ * b j) - c 0 * a0 := by ring
    rw [e2]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hc)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  have h0c : c 0 ∈ maximalIdeal R := by
    by_contra hn
    have hu : IsUnit (c 0) := by
      by_contra h
      exact hn ((mem_maximalIdeal _).mpr h)
    have hca : c 0 * a0 ∈ maximalIdeal R ^ 2 := by
      have e2 : c 0 * a0 = (c 0 * a0 + ∑ j, c j.succ * b j) - ∑ j, c j.succ * b j := by ring
      rw [e2]
      exact Ideal.sub_mem _ hc (Ideal.sum_mem _ fun j _ =>
        mul_mem_maximalIdeal_sq (hd j) ((mk_mem_maximalIdeal_iff _).mp (hb.1 j)))
    obtain ⟨v, hv⟩ := hu
    apply h0'
    have e3 : a0 = (↑v⁻¹ : R) * (c 0 * a0) := by
      rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e3]
    exact Ideal.mul_mem_left _ _ hca
  intro i
  exact Fin.cases h0c hd i

theorem exists_finset_lift_generators_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    [IsLocalRing (R ⧸ I)] [IsNoetherianRing (R ⧸ I)] :
    ∃ T : Finset R, T.card ≤ (maximalIdeal (R ⧸ I)).spanFinrank ∧
      (T : Set R) ⊆ maximalIdeal R ∧ maximalIdeal R ≤ Ideal.span (T : Set R) ⊔ I := by
  classical
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal (R ⧸ I))).exists_span_set_encard_eq_spanFinrank
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hs
  let σ : R ⧸ I → R := Function.surjInv Ideal.Quotient.mk_surjective
  have hσ : ∀ q, Ideal.Quotient.mk I (σ q) = q := Function.surjInv_eq Ideal.Quotient.mk_surjective
  have hsm : ∀ q ∈ s, q ∈ maximalIdeal (R ⧸ I) := fun q hq => hspan ▸ Submodule.subset_span hq
  refine ⟨hfin.toFinset.image σ, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    have h := hs
    rw [← Set.Finite.coe_toFinset hfin, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.le
  · intro y hy
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact (mk_mem_maximalIdeal_iff _).mp ((hσ q).symm ▸ hsm q hq)
  · intro y hy
    have hsJ : maximalIdeal (R ⧸ I) ≤
        (Ideal.span ((hfin.toFinset.image σ : Finset R) : Set R)).map (Ideal.Quotient.mk I) := by
      rw [← hspan, Submodule.span_le]
      intro q hq
      rw [← hσ q]
      refine Ideal.mem_map_of_mem _ (Ideal.subset_span ?_)
      simp only [Finset.coe_image, Set.Finite.coe_toFinset]
      exact ⟨q, hq, rfl⟩
    have := hsJ ((mk_mem_maximalIdeal_iff y).mpr hy)
    rwa [Ideal.mem_quotient_iff_mem_sup] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
