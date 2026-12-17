import Mathlib
noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IsWeaklyRegularOfHeightOfListEqLength

universe u

open IsLocalRing RingTheory.Sequence Pointwise

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

lemma exists_mem_associatedPrimes_quotSMulTop_le {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) {P : Ideal R}
    (hP : P ∈ associatedPrimes R M) :
    ∃ Q ∈ associatedPrimes R (QuotSMulTop x M), P ≤ Q ∧ x ∈ Q := by
  obtain ⟨hPp, w, hw⟩ := (isAssociatedPrime_iff).mp hP
  let N : Submodule R M :=
    { carrier := {m | ∀ p ∈ P, p • m = 0}
      add_mem' := by
        intro a b ha hb p hp
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [smul_add, ha p hp, hb p hp, add_zero]
      zero_mem' := by intro p _; exact smul_zero p
      smul_mem' := by
        intro c m hm p hp
        simp only [Set.mem_ofPred_eq] at hm ⊢
        rw [smul_comm, hm p hp, smul_zero] }
  have hwN : w ∈ N := by
    intro p hp
    rw [hw] at hp
    simpa [Submodule.mem_colon_singleton] using hp
  have hw0 : w ≠ 0 := by
    rintro rfl
    apply hPp.ne_top
    rw [hw]
    ext r
    simp [Submodule.mem_colon_singleton]
  have hNne : N ≠ ⊥ := by
    intro h
    apply hw0
    have : w ∈ (⊥ : Submodule R M) := h ▸ hwN
    simpa using this
  have hNfg : N.FG := IsNoetherian.noetherian N
  have hxN : ∃ n ∈ N, n ∉ x • N := by
    by_contra hcon
    push Not at hcon
    apply hNne
    refine Submodule.eq_bot_of_eq_pointwise_smul_of_mem_jacobson_annihilator (r := x) hNfg ?_ ?_
    · refine le_antisymm (fun n hn => hcon n hn) ?_
      intro n hn
      obtain ⟨b, hb, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hn
      exact N.smul_mem x hb
    · have hann : N.annihilator ≠ ⊤ := by
        intro h
        exact hNne (Submodule.annihilator_eq_top_iff.mp h)
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ hann]
      exact hx
  obtain ⟨n, hnN, hnx⟩ := hxN
  let nb : QuotSMulTop x M := Submodule.Quotient.mk n
  have hnb : nb ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨m', -, hm'⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp h
    apply hnx
    refine Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mpr ⟨m', ?_, hm'⟩
    intro p hp
    apply reg
    show x • (p • m') = x • 0
    rw [smul_comm, hm', hnN p hp, smul_zero]
  obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R nb hnb
  refine ⟨Q, hQ, fun p hp => hle ?_, hle ?_⟩
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    show Submodule.Quotient.mk (p • n) = (0 : QuotSMulTop x M)
    rw [hnN p hp, Submodule.Quotient.mk_zero]
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    show Submodule.Quotient.mk (x • n) = (0 : QuotSMulTop x M)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mpr ⟨n, Submodule.mem_top, rfl⟩

lemma not_mem_of_isSMulRegular_of_mem_associatedPrimes {M : Type u} [AddCommGroup M] [Module R M] {r : R}
    (reg : IsSMulRegular M r) {P : Ideal R} (hP : P ∈ associatedPrimes R M) : r ∉ P := by
  intro hr
  obtain ⟨hPp, w, hw⟩ := (isAssociatedPrime_iff).mp hP
  have h1 : r • w = 0 := by
    rw [hw] at hr
    simpa [Submodule.mem_colon_singleton] using hr
  have hw0 : w ≠ 0 := by
    rintro rfl
    apply hPp.ne_top
    rw [hw]
    ext r
    simp [Submodule.mem_colon_singleton]
  exact hw0 (reg (show r • w = r • 0 by rw [h1, smul_zero]))

theorem length_le_coheight_of_mem_associatedPrimes : ∀ (rs : List R) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M], (∀ r ∈ rs, r ∈ maximalIdeal R) → IsWeaklyRegular M rs →
    ∀ (P : Ideal R) (hP : P ∈ associatedPrimes R M),
      (rs.length : ℕ∞) ≤ Order.coheight (⟨P, hP.isPrime⟩ : PrimeSpectrum R)
  | [], _, _, _, _, _, _, _, _ => by simp
  | r :: rs, M, _, _, _, hm, hwr, P, hP => by
    rw [isWeaklyRegular_cons_iff] at hwr
    obtain ⟨Q, hQ, hPQ, hrQ⟩ := exists_mem_associatedPrimes_quotSMulTop_le (hm r (by simp)) hwr.1 hP
    have hrP : r ∉ P := not_mem_of_isSMulRegular_of_mem_associatedPrimes hwr.1 hP
    have hlt : (⟨P, hP.isPrime⟩ : PrimeSpectrum R) < ⟨Q, hQ.isPrime⟩ := by
      show P < Q
      exact lt_of_le_of_ne hPQ (fun h => hrP (h ▸ hrQ))
    have ih := length_le_coheight_of_mem_associatedPrimes rs (QuotSMulTop r M) (fun s hs => hm s (by simp [hs])) hwr.2 Q hQ
    have h2 := Order.coheight_add_one_le hlt
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_trans (add_le_add_left ih 1) h2

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IsWeaklyRegularOfHeightOfListEqLength

end
