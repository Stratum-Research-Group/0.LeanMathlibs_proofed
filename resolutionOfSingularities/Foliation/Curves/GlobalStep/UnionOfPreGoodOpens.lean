import Foliation.Curves.GlobalStep.PhiAndLocalEquations

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section Arith
variable {K : Type*} [Field K]

theorem val_mul_inv_pow_add (ν : AddValuation K (WithTop ℤ)) {g g0 : K} (hg0 : g0 ≠ 0) (k' : ℕ) {a b a' : ℤ}
    (ha : ν g = a) (hb : ν g0 = b) (ha' : ν (g * (g0 ^ k')⁻¹) = a') : a' + k' * b = a := by
  have e : g * (g0 ^ k')⁻¹ * g0 ^ k' = g := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hg0), mul_one]
  have := congrArg ν e
  rw [AddValuation.map_mul, AddValuation.map_pow, ha', hb, ha, nsmul_intCast_eq_mul] at this
  exact_mod_cast this

theorem orderOfDerivationLE_combine_index {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m k' : ℕ} (hm : 0 < m)
    {a a' b : ℤ} (hrel : a' + k' * b = a) (h1 : OrderOfDerivationLE μ θ m (a' : WithTop ℤ))
    (h2 : OrderOfDerivationLE μ θ m (b : WithTop ℤ)) : OrderOfDerivationLE μ θ ((k' + 1) * m) (a : WithTop ℤ) := by
  obtain ⟨f1, hf1, c1, d1, hc1, hd1, i1⟩ := orderOfDerivationLE_exists_int_witness hm h1
  obtain ⟨f2, hf2, c2, d2, hc2, hd2, i2⟩ := orderOfDerivationLE_exists_int_witness hm h2
  have hk : (0 : ℤ) ≤ k' := by positivity
  have hm' : (0 : ℤ) ≤ m := by positivity
  rcases le_total (d1 - c1) (d2 - c2) with h | h
  · refine orderOfDerivationLE_of_int_witness hf1 hc1 hd1 ?_
    push_cast
    have e1 : (m : ℤ) * (d1 - c1) ≤ m * (d2 - c2) := mul_le_mul_of_nonneg_left h hm'
    have e2 := mul_le_mul_of_nonneg_left (show (m : ℤ) * (d1 - c1) ≤ b by linarith) hk
    nlinarith
  · refine orderOfDerivationLE_of_int_witness hf2 hc2 hd2 ?_
    push_cast
    have e1 : (m : ℤ) * (d2 - c2) ≤ m * (d1 - c1) := mul_le_mul_of_nonneg_left h hm'
    have e2 := mul_le_mul_of_nonneg_left (show (m : ℤ) * (d2 - c2) ≤ b by linarith) hk
    nlinarith

end Arith

section Eq
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isDeltaLocalEquation_pow_index_mul {D : Derivation k K K} {X W : Model k K} {m n : ℕ} (hm : 0 < m)
    {R : Subalgebra k K} {g : K} (h : IsDeltaLocalEquation D X W m R g) :
    IsDeltaLocalEquation D X W (n * m) R (g ^ n) := by
  obtain ⟨hg, h⟩ := h
  refine ⟨pow_ne_zero n hg, fun E hE hRE ν hν OX hOX hd => ?_⟩
  obtain ⟨h1, h2⟩ := h E hE hRE ν hν OX hOX hd
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hg
  have hpow : ν (g ^ n) = ((n * a : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ha, nsmul_intCast_eq_mul]
  refine ⟨fun hlc => ?_, fun hlc l hl => ?_⟩
  · rw [AddValuation.map_pow, h1 hlc, nsmul_zero]
  · have hp := h2 hlc l hl
    rw [ha] at hp
    rw [hpow]
    obtain ⟨f, hf, c, d, hc, hd, he⟩ := orderOfDerivationEq_exists_int_witness hm hp
    have hn : (0 : ℤ) ≤ n := by positivity
    refine orderOfDerivationEq_of_int_witness (fun f' hf' c' d' hc' hd' => ?_) hf hc hd ?_
    · have h3 := orderOfDerivationEq_int_le hp hf' hc' hd'
      have h4 := mul_le_mul_of_nonneg_left h3 hn
      push_cast
      nlinarith
    · push_cast
      rw [mul_assoc, he]; ring

theorem isDeltaLocalEquation_mul_inv_pow {D : Derivation k K K} {X W : Model k K} {m k' : ℕ} (hm : 0 < m)
    {R : Subalgebra k K} {g g0 : K} (h : IsDeltaLocalEquation D X W ((k' + 1) * m) R g)
    (h0 : IsDeltaLocalEquation D X W m R g0) : IsDeltaLocalEquation D X W m R (g * (g0 ^ k')⁻¹) := by
  obtain ⟨hg, h⟩ := h
  obtain ⟨hg0, h0⟩ := h0
  have hne : g * (g0 ^ k')⁻¹ ≠ 0 := mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hg0))
  refine ⟨hne, fun E hE hRE ν hν OX hOX hd => ?_⟩
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hg
  obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hg0
  obtain ⟨a', ha'⟩ := exists_int_val_eq_of_ne_zero ν hne
  have hrel := val_mul_inv_pow_add ν hg0 k' ha hb ha'
  obtain ⟨h1, h2⟩ := h E hE hRE ν hν OX hOX hd
  obtain ⟨h3, h4⟩ := h0 E hE hRE ν hν OX hOX hd
  refine ⟨fun hlc => ?_, fun hlc l hl => ?_⟩
  · have e1 := h1 hlc
    have e3 := h3 hlc
    rw [ha] at e1; rw [hb] at e3
    have ha0 : a = 0 := by exact_mod_cast e1
    have hb0 : b = 0 := by exact_mod_cast e3
    subst ha0 hb0
    have : a' = 0 := by simpa using hrel
    rw [ha', this]; rfl
  · have p1 := h2 hlc l hl
    have p2 := h4 hlc l hl
    rw [ha] at p1; rw [hb] at p2
    have hu := orderOfDerivationEq_index_mul_unique hm (Nat.succ_pos k') p1 p2
    have : a' = b := by push_cast at hu; linarith
    rw [ha', this]; exact p2

end Eq

theorem preGoodUnion : PreGoodUnion.{u} := by
  intro k K _ _ _ _ D X W hX hW ι V hV
  have := perfectBaseField_of_charZero' k
  have hWv := isVariety_of_isPrincipalizingBlowupModel hX hW
  have hVo : ∀ i, IsOpenSubspace (V i) W := fun i => (hV i).1
  choose m hm hE hL using fun i => (hV i).2
  obtain ⟨s, hs, hcov⟩ := (ChartProperties.normalVarietyProperties k).subcover V hWv hVo
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ∏ i ∈ hs.toFinset, m i := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hMdef]; exact Finset.prod_pos (fun i _ => hm i)
  have hcov' : ∀ R ∈ ⋃ i, V i, ∃ i ∈ s, R ∈ V i := by
    intro R hR
    rw [hcov] at hR
    simpa using hR
  have hdiv : ∀ i ∈ s, ∃ k' : ℕ, M = (k' + 1) * m i := by
    intro i hi
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem m (hs.mem_toFinset.2 hi)
    rw [← hMdef] at hq
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    exact ⟨k', by rw [hq, mul_comm]⟩
  refine ⟨⟨Set.iUnion_subset (fun i => (hVo i).1), fun R hR => ?_⟩, M, hMpos, fun R hR => ?_,
    fun μ hμ R hR hc hZ OX hOX hd l hl g hg => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hR
    obtain ⟨A, hA, hRA, hAV⟩ := (hVo i).2 R hi
    exact ⟨A, hA, hRA, hAV.trans (Set.subset_iUnion V i)⟩
  · obtain ⟨i, hi, hRi⟩ := hcov' R hR
    obtain ⟨k', hk'⟩ := hdiv i hi
    obtain ⟨g, hg⟩ := hE i R hRi
    exact ⟨g ^ (k' + 1), by rw [hk']; exact isDeltaLocalEquation_pow_index_mul (hm i) hg⟩
  · obtain ⟨i, hi, hRi⟩ := hcov' R hR
    obtain ⟨k', hk'⟩ := hdiv i hi
    rw [hk'] at hg ⊢
    obtain ⟨g0, hg0⟩ := hE i R hRi
    have hq := isDeltaLocalEquation_mul_inv_pow (hm i) hg hg0
    have p1 := hL i μ hμ R hRi hc hZ OX hOX hd l hl _ hq
    have p2 := hL i μ hμ R hRi hc hZ OX hOX hd l hl _ hg0
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ hg.1
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero μ hg0.1
    obtain ⟨a', ha'⟩ := exists_int_val_eq_of_ne_zero μ hq.1
    have hrel := val_mul_inv_pow_add μ hg0.1 k' ha hb ha'
    rw [ha'] at p1; rw [hb] at p2; rw [ha]
    exact orderOfDerivationLE_combine_index (hm i) hrel p1 p2

end Foliation.Curves.GlobalStep
