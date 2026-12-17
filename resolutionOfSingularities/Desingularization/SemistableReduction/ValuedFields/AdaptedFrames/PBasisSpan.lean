import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AdmissibleSubmodule
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.InseparableMap

open Polynomial

lemma index_ne {p l0 l t : ℕ} (hp : 0 < p) (hl0 : l0 < p) (hl : l < p) (hne : l ≠ l0) (ht : p ∣ t)
    (h1 : l ≤ l0 + t) (h2 : p ∣ l0 + t - l) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · have e : l0 + t - l = (l0 - l) + t := by omega
    rw [e] at h2
    have h3 := (Nat.dvd_add_left ht).1 h2
    have h4 := Nat.le_of_dvd (by omega) h3
    omega
  · have htp : p ≤ t := Nat.le_of_dvd (by omega) ht
    have e : l0 + t - l = (p - (l - l0)) + (t - p) := by omega
    rw [e] at h2
    have h3 := (Nat.dvd_add_left (Nat.dvd_sub ht dvd_rfl)).1 h2
    have h4 := Nat.le_of_dvd (by omega) h3
    omega

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p]

lemma span_term {s : ℕ} (A : Subring R) (w : Fin s → R) (S d : R)
    (hsp : ∀ y ∈ A, MemSpan p w A (d ^ p * y)) (e : ℕ) {c : R} (hc : c ∈ A) (k : ℕ) :
    MemSpan p (Fin.cons S w : Fin (s + 1) → R) (⊤ : Subring R) (d ^ (p * (e + 1)) * c * S ^ k) := by
  obtain ⟨b, -, hbe⟩ := hsp c hc
  have h2 : S ^ k = S ^ (k % p) * (S ^ (k / p)) ^ p := by
    rw [← pow_mul, ← pow_add, mul_comm (k / p) p, Nat.mod_add_div]
  have h3 : d ^ (p * (e + 1)) * c * S ^ k
      = (d ^ p * c) * ((d ^ e * S ^ (k / p)) ^ p * S ^ (k % p)) := by
    rw [h2]; ring
  rw [h3, hbe, Finset.sum_mul]
  refine inseparableMap_sum _ _ fun J _ => ?_
  have e3 : signedSum w J * b J ^ p * ((d ^ e * S ^ (k / p)) ^ p * S ^ (k % p)) =
      signedSum (Fin.cons S w : Fin (s + 1) → R) (Fin.cons (⟨k % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) J) *
        (b J * (d ^ e * S ^ (k / p))) ^ p := by
    rw [pMonomial_cons]; ring
  rw [e3]
  exact inseparableMap_single _ _ (Subring.mem_top _)

lemma span_eq_top {s : ℕ} (T : Subalgebra κ R) (w : Fin s → R) (S a d : R) (ha : a ∈ T)
    (hsp : ∀ y ∈ T.toSubring, MemSpan p w T.toSubring (d ^ p * y)) (hgood : ∀ g, IsAdmissible T a S g) (y : R) :
    ∃ (e : ℕ) (c : (Fin (s + 1) → Fin p) → R),
      (a * d) ^ (p * e) * y = ∑ I, (∏ i, (Fin.cons S w : Fin (s + 1) → R) i ^ (I i : ℕ)) * c I ^ p := by
  obtain ⟨N, P, hP, he⟩ := hgood y
  have hpe : N ≤ p * (N + 1) := by nlinarith [hp.out.one_lt]
  set P' := C (a ^ (p * (N + 1) - N)) * P with hP'
  have hP'c : ∀ k, P'.coeff k ∈ T := fun k => by
    rw [hP', coeff_C_mul]; exact T.mul_mem (T.pow_mem ha _) (hP k)
  have h1 : (a * d) ^ (p * (N + 1)) * y =
      ∑ k ∈ Finset.range (P'.natDegree + 1), d ^ (p * (N + 1)) * P'.coeff k * S ^ k := by
    have h0 : (a * d) ^ (p * (N + 1)) * y
        = d ^ (p * (N + 1)) * (a ^ (p * (N + 1) - N) * (a ^ N * y)) := by
      rw [mul_pow, ← mul_assoc (a ^ (p * (N + 1) - N)), ← pow_add, Nat.sub_add_cancel hpe]; ring
    rw [h0, he, ← eval_C_mul, ← hP', eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : MemSpan p (Fin.cons S w : Fin (s + 1) → R) (⊤ : Subring R) ((a * d) ^ (p * (N + 1)) * y) := by
    rw [h1]
    exact inseparableMap_sum _ _ fun k _ => span_term T.toSubring w S d hsp N (hP'c k) k
  obtain ⟨c, -, hc⟩ := h2
  exact ⟨N + 1, c, hc⟩

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.InseparableMap
