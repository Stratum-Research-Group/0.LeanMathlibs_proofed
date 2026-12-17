import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SumMulPow

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace IsometryExtension

lemma exists_le_norm_of_le_norm_sum {P : Type u} [NormedField P] [IsUltrametricDist P] {ι : Type*}
    (s : Finset ι) (f : ι → P) (c : ℝ) (h : c ≤ ‖∑ i ∈ s, f i‖) (hc : 0 < c) :
    ∃ i ∈ s, c ≤ ‖f i‖ := by
  by_contra hne
  push_neg at hne
  have : ‖∑ i ∈ s, f i‖ < c := by
    refine Finset.sum_induction f (fun x => ‖x‖ < c) (fun x y hx hy => ?_) (by simpa) hne
    exact (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  linarith

end IsometryExtension

open Desingularization.SemistableReduction.AlgClosedValuedFields.IsometryExtension in
theorem distPerfectClosureTensorEq {p : ℕ} : DistPerfectClosureTensorEq p := by
  intro P _ _ _ _ L F N a hLF hFN hpw hT c y e r r' hc hy hcy hrr
  obtain ⟨n, l, m, hl, hm, rfl⟩ := isSumMulPow_of_mem_sup_iterateFrobeniusImage hLF hFN hy
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hcy
  have hQ : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hRr : ‖c - ∑ s, l s * m s ^ p ^ a‖ ^ p ^ e ≤ r ^ p ^ e :=
    pow_le_pow_left₀ (norm_nonneg _) hcy _
  have hrQ : r ^ p ^ e < r' ^ p ^ e := pow_lt_pow_left₀ hrr hr0 hQ.ne'
  obtain ⟨C, hC1, hCr⟩ : ∃ C : ℝ, 1 < C ∧ C * r ^ p ^ e < r' ^ p ^ e := by
    rcases eq_or_lt_of_le (pow_nonneg hr0 (p ^ e)) with h0 | h0
    · refine ⟨2, by norm_num, ?_⟩
      rw [← h0]; simpa [← h0] using hrQ
    · obtain ⟨C, h1, h2⟩ := exists_between ((one_lt_div h0).2 hrQ)
      exact ⟨C, h1, (lt_div_iff₀ h0).1 h2⟩
  have hfin : ∀ t : ℝ, 0 ≤ t → t ^ p ^ e < r' ^ p ^ e → t ≤ r' := fun t ht h =>
    ((pow_lt_pow_iff_left₀ ht (hr0.trans hrr.le) hQ.ne').1 h).le
  let x : Fin (n + 1) → P := Fin.cons (c ^ p ^ e) (fun s => l s ^ p ^ e)
  let yv : Fin (n + 1) → P := Fin.cons 1 (fun s => -(m s ^ p ^ (a + e)))
  have hfrob : (c - ∑ s, l s * m s ^ p ^ a) ^ p ^ e =
      c ^ p ^ e - ∑ s, l s ^ p ^ e * m s ^ p ^ (a + e) := by
    have h := map_sub (iterateFrobenius P p e) c (∑ s, l s * m s ^ p ^ a)
    rw [map_sum] at h
    simp only [map_mul, map_pow, iterateFrobenius_def] at h
    rw [h]; congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← pow_mul, ← pow_add, Nat.add_comm e a]
  have hsum : ∑ s, x s * yv s = (c - ∑ s, l s * m s ^ p ^ a) ^ p ^ e := by
    rw [hfrob]
    simp [x, yv, Fin.sum_univ_succ, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hxF : ∀ s, x s ∈ F := by
    intro s
    refine Fin.cases ?_ (fun i => ?_) s
    · simpa [x] using hc
    · simpa [x] using F.pow_mem (hLF (hl i)) _
  have hyN : ∀ s, yv s ∈ iterateFrobeniusImage p (a + e) N := by
    intro s
    refine Fin.cases ?_ (fun i => ?_) s
    · simpa [yv] using (_root_.Desingularization.SemistableReduction.AlgClosedValuedFields.iterateFrobeniusImage p (a + e) N).one_mem
    · refine mem_iterateFrobeniusImage.2 ⟨-m i, N.neg_mem (hm i), ?_⟩
      have h := map_neg (iterateFrobenius P p (a + e)) (m i)
      simp only [iterateFrobenius_def] at h
      simpa [yv] using h
  obtain ⟨r2, y', A, -, hA, h3, h4⟩ := hT (a + e) (n + 1) x yv hxF hyN C hC1
  rw [hsum, norm_pow] at h3 h4
  have hCR : C * ‖c - ∑ s, l s * m s ^ p ^ a‖ ^ p ^ e < r' ^ p ^ e :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRr (by linarith)) hCr
  by_cases hbig : ‖c ^ p ^ e‖ ≤ C * ‖c - ∑ s, l s * m s ^ p ^ a‖ ^ p ^ e
  · refine ⟨0, L.zero_mem, ?_⟩
    rw [sub_zero]
    exact hfin _ (norm_nonneg _) (by rw [← norm_pow]; linarith)
  push_neg at hbig
  have h30 := h3 0
  simp only [x, yv, Fin.cons_zero] at h30
  have hcpos : 0 < ‖c ^ p ^ e‖ :=
    lt_of_le_of_lt (mul_nonneg (by linarith) (pow_nonneg (norm_nonneg _) _)) hbig
  have h1S : ‖1 - ∑ s', A 0 s' * y' s'‖ < 1 := by
    by_contra hh; push_neg at hh
    nlinarith
  have hS : 1 ≤ ‖∑ s', A 0 s' * y' s'‖ := by
    have := IsUltrametricDist.norm_add_le_max (1 - ∑ s', A 0 s' * y' s') (∑ s', A 0 s' * y' s')
    rw [sub_add_cancel, norm_one] at this
    rcases le_max_iff.1 this with h | h
    · linarith
    · exact h
  obtain ⟨j, -, hj⟩ := exists_le_norm_of_le_norm_sum Finset.univ _ 1 hS one_pos
  have hA0 : A 0 j ≠ 0 := by
    intro h0; rw [h0, zero_mul, norm_zero] at hj; linarith
  choose b hbF hbA using fun s s' => mem_iterateFrobeniusImage.1 (hA s s')
  let x0 : P := -(∑ s : Fin n, b s.succ j ^ p ^ a * l s) / b 0 j ^ p ^ a
  have hx0 : x0 ∈ L := by
    refine L.div_mem (L.neg_mem (L.sum_mem (fun s _ => L.mul_mem ?_ (hl s)))) ?_
    · exact hpw (mem_iterateFrobeniusImage.2 ⟨_, hbF _ _, rfl⟩)
    · exact hpw (mem_iterateFrobeniusImage.2 ⟨_, hbF _ _, rfl⟩)
  have hbpow : ∀ s s', (b s s' ^ p ^ a) ^ p ^ e = A s s' := by
    intro s s'; rw [← hbA, ← pow_mul, ← pow_add]
  have hkey : (c - x0) ^ p ^ e = (∑ s, A s j * x s) / A 0 j := by
    have h := map_sub (iterateFrobenius P p e) c x0
    simp only [x0, map_div₀, map_neg, map_sum, map_mul, iterateFrobenius_def, hbpow] at h
    rw [h, Fin.sum_univ_succ]
    simp only [x, Fin.cons_zero, Fin.cons_succ]
    field_simp
    ring
  refine ⟨x0, hx0, hfin _ (norm_nonneg _) ?_⟩
  rw [← norm_pow, hkey, norm_div]
  have h4j := h4 j
  have hu : ‖∑ s, A s j * x s‖ / ‖A 0 j‖ ≤ ‖∑ s, A s j * x s‖ * ‖y' j‖ := by
    rw [div_le_iff₀ (norm_pos_iff.2 hA0)]
    rw [norm_mul] at hj
    nlinarith [norm_nonneg (∑ s, A s j * x s)]
  linarith

end Desingularization.SemistableReduction.AlgClosedValuedFields
