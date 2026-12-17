import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Dehomogenization

variable {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

lemma totalDegree_C_mul_prod_X_pow_le (a : κ) {e : ℕ} (k : Fin e → ℕ) :
    (C a * ∏ i, (X i : MvPolynomial (Fin e) κ) ^ k i).totalDegree ≤ ∑ i, k i := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  rw [totalDegree_X, mul_one]

lemma exists_monomial_eq_sum_mul_pow {ι : Type} [Fintype ι] (w : ι → κ)
    (hspan : ∀ x : κ, ∃ c : ι → κ, x = ∑ I, w I * c I ^ p) {e : ℕ} (s : Fin e →₀ ℕ) (a : κ) :
    ∃ cc : ι × (Fin e → Fin p) → MvPolynomial (Fin e) κ,
      monomial s a = ∑ x, (C (w x.1) * ∏ k, X k ^ (x.2 k : ℕ)) * cc x ^ p ∧
      ∀ x, (cc x).totalDegree ≤ Finsupp.degree s / p := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨c, hc⟩ := hspan a
  let β₀ : Fin e → Fin p := fun k => ⟨s k % p, Nat.mod_lt _ hp.pos⟩
  let P : MvPolynomial (Fin e) κ := ∏ k, X k ^ (s k / p)
  refine ⟨fun x => if x.2 = β₀ then C (c x.1) * P else 0, ?_, ?_⟩
  · have hmono : monomial s a = C a * ∏ k, (X k : MvPolynomial (Fin e) κ) ^ s k := by
      rw [monomial_eq, Finsupp.prod_fintype]; intro i; rw [pow_zero]
    have hCa : (C a : MvPolynomial (Fin e) κ) = ∑ I, C (w I) * C (c I) ^ p := by
      rw [hc, map_sum]; simp only [map_mul, map_pow]
    have hprod : ∏ k, (X k : MvPolynomial (Fin e) κ) ^ s k =
        (∏ k, X k ^ (β₀ k : ℕ)) * P ^ p := by
      simp only [P, β₀, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      rw [mul_comm (s k / p) p]
      exact (Nat.mod_add_div (s k) p).symm
    have hterm : ∀ x : ι × (Fin e → Fin p),
        (C (w x.1) * ∏ k, X k ^ (x.2 k : ℕ)) * (if x.2 = β₀ then C (c x.1) * P else 0) ^ p =
        if x.2 = β₀ then (C (w x.1) * ∏ k, X k ^ (β₀ k : ℕ)) * (C (c x.1) * P) ^ p else 0 := by
      intro x
      split_ifs with h
      · rw [h]
      · rw [zero_pow hp.ne_zero, mul_zero]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hmono, hCa, hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  · intro x
    dsimp only
    split_ifs
    · refine (totalDegree_C_mul_prod_X_pow_le _ _).trans ?_
      rw [Nat.le_div_iff_mul_le hp.pos, Finset.sum_mul]
      calc ∑ i, s i / p * p ≤ ∑ i, s i := Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        _ = Finsupp.degree s := by
          rw [Finsupp.degree]
          exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
            simpa using hi)).symm
    · simp

lemma exists_eq_sum_mul_pow_with_totalDegree_le {ι : Type} [Fintype ι] (w : ι → κ)
    (hspan : ∀ x : κ, ∃ c : ι → κ, x = ∑ I, w I * c I ^ p) {e : ℕ} (r : MvPolynomial (Fin e) κ) :
    ∃ c : ι × (Fin e → Fin p) → MvPolynomial (Fin e) κ,
      r = ∑ x, (C (w x.1) * ∏ k, X k ^ (x.2 k : ℕ)) * c x ^ p ∧
      ∀ x, (c x).totalDegree ≤ r.totalDegree / p := by
  classical
  have := fun s : Fin e →₀ ℕ => exists_monomial_eq_sum_mul_pow w hspan s (coeff s r)
  choose cc hcc hdeg using this
  refine ⟨fun x => ∑ s ∈ r.support, cc s x, ?_, ?_⟩
  · conv_lhs => rw [r.as_sum]
    simp_rw [sum_pow_char, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => hcc s
  · intro x
    apply totalDegree_finsetSum_le
    intro s hs
    exact (hdeg s x).trans (Nat.div_le_div_right (le_totalDegree hs))

lemma exists_family_eq_sum_mul_pow_pow {ι : Type} [Fintype ι] (w : ι → κ)
    (hspan : ∀ x : κ, ∃ c : ι → κ, x = ∑ I, w I * c I ^ p) (e d : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (b : J → MvPolynomial (Fin e) κ), ∀ r : MvPolynomial (Fin e) κ,
      ∃ c : J → MvPolynomial (Fin e) κ, r = ∑ x, b x * c x ^ p ^ d ∧
        ∀ x, (c x).totalDegree ≤ r.totalDegree / p ^ d := by
  induction d with
  | zero => exact ⟨Unit, inferInstance, fun _ => 1, fun r => ⟨fun _ => r, by simp, fun _ => by simp⟩⟩
  | succ d ih =>
    obtain ⟨J, _, b, hb⟩ := ih
    refine ⟨J × (ι × (Fin e → Fin p)), inferInstance,
      fun x => b x.1 * (C (w x.2.1) * ∏ k, X k ^ (x.2.2 k : ℕ)) ^ p ^ d, ?_⟩
    intro r
    obtain ⟨c, hc, hcd⟩ := hb r
    choose c1 hc1 hc1d using fun x => exists_eq_sum_mul_pow_with_totalDegree_le w hspan (c x)
    refine ⟨fun x => c1 x.1 x.2, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      conv_lhs => rw [hc]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc1 x, sum_pow_char_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_pow, ← pow_mul, pow_succ]
      ring
    · intro x
      refine (hc1d x.1 x.2).trans ?_
      calc (c x.1).totalDegree / p ≤ (r.totalDegree / p ^ d) / p := Nat.div_le_div_right (hcd x.1)
        _ = r.totalDegree / p ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]

end Desingularization.NonarchimedeanAnalysis.Dehomogenization
