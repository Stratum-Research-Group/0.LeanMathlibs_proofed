import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PolynomialDerivationFamily
open Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {R : Type u} [CommRing R]

theorem weakJacobianCondition_polynomialDerFamily {ι : Type} (d : ι → IntDerivation R) (hR : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) (h : WeakJacobianCondition d) : WeakJacobianCondition (polynomialDerFamily d) := by
  rw [weakJacobianCondition_iff_forall_weakJacobianConditionAt]
  intro Q hQ
  set q := Q.comap C with hqdef
  have hqp : q.IsPrime := Ideal.comap_isPrime C Q
  have hq : WeakJacobianConditionAt d q := (weakJacobianCondition_iff_forall_weakJacobianConditionAt d).1 h q hqp
  set π := Ideal.Quotient.mk q
  have hCmem : ∀ r, C r ∈ Q ↔ r ∈ q := fun r => Iff.rfl
  have hzero : ∀ z : R[X], z.map π = 0 → z ∈ Q := fun z hz =>
    mem_of_coeff_mem_comap_C Q z ((map_mk_eq_zero_iff q z).1 hz)
  intro x hx hdx
  have hdX : derivative x ∈ Q := by
    have := hdx none
    simpa [polynomialDerFamily, polynomialDerivative_apply] using this
  have hdk : ∀ k, (polynomialCoeffDer (d k)).1 x ∈ Q := fun k => hdx (some k)
  by_cases hA : ∀ z ∈ Q, z.map π = 0
  · exact exists_not_mem_mul_mem_sq_of_coeff_mem d Q hq x ((map_mk_eq_zero_iff q x).1 (hA x hx)) hdk
  push Not at hA
  have hex : ∃ n, ∃ z ∈ Q, z.map π ≠ 0 ∧ (z.map π).natDegree = n := by
    obtain ⟨z, hz, hz0⟩ := hA
    exact ⟨_, z, hz, hz0, rfl⟩
  classical
  obtain ⟨g, hgQ, hg0, hgn⟩ := Nat.find_spec hex
  set n₀ := Nat.find hex
  have hmin : ∀ z ∈ Q, z.map π ≠ 0 → n₀ ≤ (z.map π).natDegree := fun z hz hz0 =>
    Nat.find_min' hex ⟨z, hz, hz0, rfl⟩
  have hn₀ : 1 ≤ n₀ := by
    by_contra hc
    have h0 : (g.map π).natDegree = 0 := by omega
    have hgC := eq_C_of_natDegree_eq_zero h0
    have hz : g - C (g.coeff 0) ∈ Q := hzero _ (by
      rw [Polynomial.map_sub, map_C, hgC, coeff_map, sub_self])
    have hc0 : g.coeff 0 ∈ q := (hCmem _).1 (by simpa using Q.sub_mem hgQ hz)
    apply hg0
    rw [hgC, coeff_map, Ideal.Quotient.eq_zero_iff_mem.2 hc0, map_zero]
  have hdg : derivative g ∉ Q := by
    intro hm
    have hne : (derivative g).map π ≠ 0 := by
      rw [← derivative_map]
      intro h0
      have hc := congrArg (fun p => p.coeff (n₀ - 1)) h0
      simp only [coeff_derivative, coeff_zero] at hc
      rw [show n₀ - 1 + 1 = n₀ by omega] at hc
      have hl : (g.map π).coeff n₀ ≠ 0 := by
        rw [← hgn]
        exact mt leadingCoeff_eq_zero.1 hg0
      have hu : ((n₀ - 1 : ℕ) + 1 : R ⧸ q) ≠ 0 := by
        have := (hR n₀ (by omega)).map π
        rw [map_natCast] at this
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn₀]
        exact this.ne_zero
      exact mul_ne_zero hl hu hc
    have h1 := hmin _ hm hne
    have h2 : ((derivative g).map π).natDegree < n₀ := by
      rw [← derivative_map, ← hgn]
      exact natDegree_derivative_lt (by omega)
    omega
  obtain ⟨s, hs, c, r, hcr, hr⟩ := exists_C_mul_eq_mul_add_natDegree_lt q g n₀ hn₀ hgn hg0 _ x le_rfl
  have hrx : r = C s * x - c * g := by rw [hcr]; ring
  have hrQ : r ∈ Q := by
    rw [hrx]
    exact Q.sub_mem (Q.mul_mem_left _ hx) (Q.mul_mem_left _ hgQ)
  have hr0 : r.map π = 0 := by
    by_contra hne
    exact absurd (hmin r hrQ hne) (not_le.2 (hr hne))
  have hdr : derivative r ∈ Q := hzero _ (by rw [← derivative_map, hr0, derivative_zero])
  have hcQ : c ∈ Q := by
    have h1 : derivative (C s * x) = derivative c * g + c * derivative g + derivative r := by
      rw [hcr, derivative_add, derivative_mul]
    rw [derivative_C_mul] at h1
    have h2 : c * derivative g ∈ Q := by
      have : c * derivative g = C s * derivative x - derivative c * g - derivative r := by
        rw [h1]; ring
      rw [this]
      exact Q.sub_mem (Q.sub_mem (Q.mul_mem_left _ hdX) (Q.mul_mem_left _ hgQ)) hdr
    exact (hQ.mem_or_mem h2).resolve_right hdg
  have hdkr : ∀ k, (polynomialCoeffDer (d k)).1 r ∈ Q := fun k => by
    rw [hrx, map_sub, (polynomialCoeffDer (d k)).2, (polynomialCoeffDer (d k)).2]
    exact Q.sub_mem (Q.add_mem (Q.mul_mem_left _ (hdk k)) (Q.mul_mem_right _ hx))
      (Q.add_mem (Q.mul_mem_right _ hcQ) (Q.mul_mem_right _ hgQ))
  obtain ⟨t, ht, htr⟩ := exists_not_mem_mul_mem_sq_of_coeff_mem d Q hq r ((map_mk_eq_zero_iff q r).1 hr0) hdkr
  refine ⟨t * C s, fun hm => ?_, ?_⟩
  · rcases hQ.mem_or_mem hm with h | h
    · exact ht h
    · exact hs h
  · have : t * C s * x = t * (c * g) + t * r := by rw [mul_assoc, hcr]; ring
    rw [this, pow_two]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hcQ hgQ)) ?_
    rw [← pow_two]
    exact htr

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
