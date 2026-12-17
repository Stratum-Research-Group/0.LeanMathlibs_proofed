import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.FormallyEtaleLifting

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

open Finset

variable {B : Type*} [CommRing B]

theorem geom_sum_mul_pow_mem_of_sub_mem (K : Ideal B) (p : ℕ) (hp : (p : B) ∈ K) {x y : B} (h : x - y ∈ K) :
    ∑ i ∈ range p, x ^ i * y ^ (p - 1 - i) ∈ K := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hxy : Ideal.Quotient.mk K x = Ideal.Quotient.mk K y := Ideal.Quotient.eq.mpr h
  have hp0 : ((p : ℕ) : B ⧸ K) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk K), Ideal.Quotient.eq_zero_iff_mem]; exact hp
  simp only [map_sum, map_mul, map_pow, hxy]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [← pow_add, show i + (p - 1 - i) = p - 1 by have := Finset.mem_range.mp hi; omega])]
  simp [hp0]

theorem pow_sub_pow_mem_pow_succ (K : Ideal B) (p : ℕ) (hp : (p : B) ∈ K) {k : ℕ} (hk : 1 ≤ k) {x y : B}
    (h : x - y ∈ K ^ k) : x ^ p - y ^ p ∈ K ^ (k + 1) := by
  rw [← geom_sum₂_mul, pow_succ, mul_comm]
  exact Ideal.mul_mem_mul (geom_sum_mul_pow_mem_of_sub_mem K p hp (Ideal.pow_le_self (by omega) h)) h

variable {S : Type*} [CommRing S] {p d : ℕ} {t : Fin d → S}

def IsPBasisSpanningModPrime (p : ℕ) (t : Fin d → S) : Prop :=
  ∀ s : S, ∃ (c : (Fin d → Fin p) → S) (s' : S), s = ∑ α, c α ^ p * monomial t α + (p : S) * s'

theorem map_monomial (f : S →+* B) (α : Fin d → Fin p) : f (monomial t α) = monomial (fun i => f (t i)) α := by
  simp [monomial, map_prod, map_pow]

theorem sub_mem_pow_succ_of_sub_mem_pow (hs : IsPBasisSpanningModPrime p t) (K : Ideal B) (hp : (p : B) ∈ K) (f g : S →+* B)
    (ht : ∀ i, f (t i) = g (t i)) {k : ℕ} (hk : 1 ≤ k) (h : ∀ s, f s - g s ∈ K ^ k) :
    ∀ s, f s - g s ∈ K ^ (k + 1) := by
  intro s
  obtain ⟨c, s', rfl⟩ := hs s
  have hm : ∀ α : Fin d → Fin p, g (monomial t α) = f (monomial t α) := by
    intro α; rw [map_monomial, map_monomial]; simp [ht]
  have key : f (∑ α, c α ^ p * monomial t α + (p : S) * s') - g (∑ α, c α ^ p * monomial t α + (p : S) * s')
      = (∑ α, (f (c α) ^ p - g (c α) ^ p) * f (monomial t α)) + (p : B) * (f s' - g s') := by
    simp only [map_add, map_sum, map_mul, map_pow, map_natCast, hm, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [key]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun α _ => Ideal.mul_mem_right _ _ ?_) ?_
  · exact pow_sub_pow_mem_pow_succ K p hp hk (by simpa using h (c α))
  · rw [pow_succ']; exact Ideal.mul_mem_mul hp (h s')

theorem sub_mem_pow_of_sub_mem (hs : IsPBasisSpanningModPrime p t) (K : Ideal B) (hp : (p : B) ∈ K) (f g : S →+* B)
    (ht : ∀ i, f (t i) = g (t i)) (h : ∀ s, f s - g s ∈ K) :
    ∀ k, 1 ≤ k → ∀ s, f s - g s ∈ K ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h
    · exact sub_mem_pow_succ_of_sub_mem_pow hs K hp f g ht hn (ih hn)

theorem ringHom_eq_of_isNilpotent (hs : IsPBasisSpanningModPrime p t) (K : Ideal B) (hp : (p : B) ∈ K) (hK : IsNilpotent K)
    (f g : S →+* B) (ht : ∀ i, f (t i) = g (t i)) (h : ∀ s, f s - g s ∈ K) : f = g := by
  obtain ⟨N, hN⟩ := hK
  ext s
  have := sub_mem_pow_of_sub_mem hs K hp f g ht h (N + 1) (by omega) s
  have h0 : K ^ (N + 1) = ⊥ := by
    rw [pow_succ, hN]; simp
  rw [h0, Ideal.mem_bot, sub_eq_zero] at this
  exact this

theorem isPBasisSpanningModPrime_of_isPBasis (h : IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i))) :
    IsPBasisSpanningModPrime p t := by
  intro s
  obtain ⟨cb, hcb, -⟩ := h (Ideal.Quotient.mk _ s)
  let c : (Fin d → Fin p) → S := fun α => (Ideal.Quotient.mk_surjective (cb α)).choose
  have hc : ∀ α, Ideal.Quotient.mk (Ideal.span {(p : S)}) (c α) = cb α :=
    fun α => (Ideal.Quotient.mk_surjective (cb α)).choose_spec
  have hmem : s - ∑ α, c α ^ p * monomial t α ∈ Ideal.span {(p : S)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hcb]
    simp only [map_sum, map_mul, map_pow, map_monomial, hc, sub_self]
  obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨c, s', by rw [mul_comm, hs']; ring⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting
