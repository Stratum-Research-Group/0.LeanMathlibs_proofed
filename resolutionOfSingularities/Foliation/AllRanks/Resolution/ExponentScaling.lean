import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ExponentScaling

open Polynomial Resolution

variable {M : Type u} [CommRing M]

def IsIntegralOverIdeal (I : Ideal M) (f : M) : Prop := IsIntegral (reesAlgebra I) (C f * X : M[X])

theorem coeff_mul_C_mul_X_pow (a : M[X]) (f : M) (i n : ℕ) (hi : i ≤ n) :
    (a * (C f * X) ^ i).coeff n = a.coeff (n - i) * f ^ i := by
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow', if_pos hi, coeff_mul_C]

theorem exists_integral_equation_of_isIntegralOverIdeal (I : Ideal M) (f : M) (h : IsIntegralOverIdeal I f) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ b : ℕ → M, (∀ j, 1 ≤ j → j ≤ n → b j ∈ I ^ j) ∧
      f ^ n + ∑ j ∈ Finset.range n, b (j + 1) * f ^ (n - (j + 1)) = 0 := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact ⟨1, le_rfl, fun _ => 0, fun j _ _ => by simp, Subsingleton.elim _ _⟩
  obtain ⟨p, hmon, hp⟩ := h
  have hp1 : p ≠ 1 := by
    rintro rfl
    simp at hp
  have hn : 0 < p.natDegree := hmon.natDegree_pos.mpr hp1
  refine ⟨p.natDegree, hn, fun j => ((p.coeff (p.natDegree - j) : reesAlgebra I) : M[X]).coeff j,
    fun j _ _ => (mem_reesAlgebra_iff I _).mp (p.coeff (p.natDegree - j)).2 j, ?_⟩
  have h2 := congrArg (fun q : M[X] => q.coeff p.natDegree) hp
  simp only [coeff_zero] at h2
  rw [eval₂_eq_sum_range, finsetSum_coeff] at h2
  rw [Finset.sum_congr rfl (fun i hi => coeff_mul_C_mul_X_pow _ f i p.natDegree
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))] at h2
  rw [Finset.sum_range_succ, Nat.sub_self] at h2
  have hlead : ((algebraMap (reesAlgebra I) M[X]) (p.coeff p.natDegree)).coeff 0 = 1 := by
    rw [hmon.coeff_natDegree, _root_.map_one, Polynomial.coeff_one_zero]
  rw [hlead, one_mul] at h2
  rw [← h2, add_comm]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  have e1 : p.natDegree - 1 - j + 1 = p.natDegree - j := by omega
  have e2 : p.natDegree - (p.natDegree - j) = j := by omega
  simp only []
  rw [e1, e2]
  rfl

theorem isIntegralOverIdeal_of_pow_mem_pow (I : Ideal M) (y : M) (D : ℕ) (hD : 1 ≤ D) (hy : y ^ D ∈ I ^ D) :
    IsIntegralOverIdeal I y := by
  unfold IsIntegralOverIdeal
  refine IsIntegral.of_pow (n := D) (by omega) ?_
  have hm : (C y * X) ^ D ∈ reesAlgebra I := by
    rw [mul_pow, ← C_pow, C_mul_X_pow_eq_monomial]
    exact reesAlgebra.monomial_mem.mpr hy
  exact isIntegral_algebraMap (R := reesAlgebra I) (A := M[X]) (x := ⟨_, hm⟩)

theorem isIntegralOverIdeal_of_mem_span (I : Ideal M) (s : Set M) (hs : ∀ y ∈ s, IsIntegralOverIdeal I y) (f : M)
    (hf : f ∈ Ideal.span s) : IsIntegralOverIdeal I f := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero =>
    unfold IsIntegralOverIdeal
    rw [C_0, zero_mul]
    exact isIntegral_zero
  | add x y _ _ hx hy =>
    unfold IsIntegralOverIdeal at *
    rw [C_add, add_mul]
    exact hx.add hy
  | smul a x _ hx =>
    unfold IsIntegralOverIdeal at *
    rw [smul_eq_mul, C_mul, mul_assoc]
    have ha : IsIntegral (reesAlgebra I) (C a : M[X]) := by
      have hm : (C a : M[X]) ∈ reesAlgebra I := Subalgebra.algebraMap_mem _ a
      exact isIntegral_algebraMap (R := reesAlgebra I) (A := M[X]) (x := ⟨_, hm⟩)
    exact ha.mul hx

theorem exists_pow_prod_mem_pow_of_gens (I0 : Ideal M) (N : ℚ) : ∀ (l : List (M × ℚ)),
    (∀ p ∈ l, ∃ m : ℕ, 1 ≤ m ∧ p.1 ^ m ∈ I0 ∧ (m : ℚ) * p.2 = N) →
    ∃ D k : ℕ, 1 ≤ D ∧ (l.map Prod.fst).prod ^ D ∈ I0 ^ k ∧
      (D : ℚ) * (l.map Prod.snd).sum ≤ k * N
  | [], _ => ⟨1, 0, le_rfl, by simp, by simp⟩
  | p :: l, h => by
    obtain ⟨m, hm1, hmI, hmN⟩ := h p List.mem_cons_self
    obtain ⟨D, k, hD, hy, hle⟩ := exists_pow_prod_mem_pow_of_gens I0 N l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨m * D, D + k * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      have e : (p.1 * (l.map Prod.fst).prod) ^ (m * D) = (p.1 ^ m) ^ D * ((l.map Prod.fst).prod ^ D) ^ m := by
        ring
      rw [e, pow_add, pow_mul I0 k m]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hmI D) (Ideal.pow_mem_pow hy m)
    · simp only [List.map_cons, List.sum_cons]
      push_cast
      have e1 : (m : ℚ) * D * p.2 = D * N := by rw [← hmN]; ring
      have e2 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℚ) m)
      nlinarith [e1, e2]

theorem integral_Jr_mul_over_Jr_pow : AnyUniverse.ReesComponentIntegralOverPower.{u} := by
  intro M _ Δ r hr ci v h c hc f hf
  obtain ⟨-, hw, hN, -, -, -, -, -, -, hSJ, -⟩ := h
  apply exists_integral_equation_of_isIntegralOverIdeal
  refine isIntegralOverIdeal_of_mem_span _ _ ?_ f hf
  rintro y ⟨l, hl, hsum, rfl⟩
  have hw' : (0 : ℚ) < ci.denominator := by exact_mod_cast hw
  have hN' : (0 : ℚ) < ci.exponent := by exact_mod_cast hN
  obtain ⟨D, k, hD, hy, hle⟩ := exists_pow_prod_mem_pow_of_gens (ci.reesIdeal ci.exponent) (ci.exponent : ℚ) l (by
    intro p hp
    obtain ⟨g, n, hgn, rfl⟩ := hl p hp
    obtain ⟨hn, m, hm⟩ := hSJ _ hgn
    have e : (m : ℚ) * ((n : ℚ) / ci.denominator) = ci.exponent := by
      have hm' : (ci.exponent : ℚ) * ci.denominator = m * n := by exact_mod_cast hm
      field_simp
      linarith
    refine ⟨m, ?_, ?_, e⟩
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hm
        omega
      · exact h0
    · refine Ideal.subset_span ⟨List.replicate m (g, (n : ℚ) / ci.denominator), fun q hq => ?_, ?_, ?_⟩
      · rw [List.eq_of_mem_replicate hq]
        exact ⟨g, n, hgn, rfl⟩
      · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
        rw [e]
      · simp [List.map_replicate, List.prod_replicate])
  refine isIntegralOverIdeal_of_pow_mem_pow _ _ D hD ?_
  rw [← pow_mul]
  refine Ideal.pow_le_pow_right ?_ hy
  have hs : (c : ℚ) * ci.exponent ≤ (l.map Prod.snd).sum := by exact_mod_cast hsum
  have h3 : ((c * D : ℕ) : ℚ) * ci.exponent ≤ k * ci.exponent := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℚ) D)]
  exact_mod_cast le_of_mul_le_mul_right h3 hN'

end Foliation.AllRanks.Resolution.ExponentScaling

theorem Foliation.AllRanks.Resolution.integral_Jr_mul_over_Jr_pow : AnyUniverse.ReesComponentIntegralOverPower.{u} := ExponentScaling.integral_Jr_mul_over_Jr_pow
