import Desingularization.LogResolution.UniformizationStates.CoeffsNormBounded
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

theorem mem_lifts_subtype_iff (A : Subring M) {p : M[X]} : p ∈ lifts A.subtype ↔ ∀ i, p.coeff i ∈ A := by
  rw [lifts_iff_coeff_lifts]
  refine forall_congr' fun i => ⟨?_, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rintro ⟨x, hx⟩; rw [← hx]; exact x.2

theorem X_pow_add_sum_C_mul_X_pow_mem_lifts (A : Subring M) (m : ℕ) (d : Fin m → M) (hd : ∀ j, d j ∈ A) :
    (X ^ m + ∑ j, C (d j) * X ^ (j : ℕ) : M[X]) ∈ lifts A.subtype := by
  refine (lifts A.subtype).add_mem (X_pow_mem_lifts _ _) ((lifts A.subtype).sum_mem fun j _ => ?_)
  refine (lifts A.subtype).mul_mem ?_ (X_pow_mem_lifts _ _)
  exact C_mem_lifts A.subtype ⟨d j, hd j⟩

theorem eval_X_pow_add_sum_C_mul_X_pow (m : ℕ) (d : Fin m → M) (y : M) :
    (X ^ m + ∑ j, C (d j) * X ^ (j : ℕ) : M[X]).eval y = y ^ m + ∑ j, d j * y ^ (j : ℕ) := by
  simp [eval_finsetSum]

theorem exists_monic_relation_eval_of_monic_root (A : Subring M) {θ : M} {g : M[X]} (hg : g.Monic) (hgA : ∀ i, g.coeff i ∈ A)
    (hgθ : g.eval θ = 0) {f : M[X]} (hf : ∀ i, f.coeff i ∈ A) :
    ∃ n, ∃ c : Fin n → M, (∀ i, c i ∈ A) ∧
      (f.eval θ) ^ n + ∑ i, c i * (f.eval θ) ^ (i : ℕ) = 0 := by
  obtain ⟨g₀, hg₀⟩ := exists_map_subtype_eq A hgA
  obtain ⟨f₀, hf₀⟩ := exists_map_subtype_eq A hf
  have hg₀m : g₀.Monic := by
    rw [Monic, leadingCoeff] at hg ⊢
    rw [← hg₀, natDegree_map_eq_of_injective A.subtype_injective, coeff_map] at hg
    exact A.subtype_injective (by rw [hg]; rfl)
  have hθ : IsIntegral A θ := ⟨g₀, hg₀m, by
    rw [eval₂_eq_eval_map]; change eval θ (g₀.map A.subtype) = 0; rw [hg₀]; exact hgθ⟩
  have hmem : f.eval θ ∈ Algebra.adjoin A {θ} := by
    have : f.eval θ = aeval θ f₀ := by
      rw [aeval_def, eval₂_eq_eval_map]; change _ = eval θ (f₀.map A.subtype); rw [hf₀]
    rw [this]; exact aeval_mem_adjoin_singleton A θ
  obtain ⟨F, hFm, hF⟩ := adjoin_le_integralClosure hθ hmem
  refine ⟨F.natDegree, fun i => (F.coeff i : M), fun i => (F.coeff i).2, ?_⟩
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hFm.coeff_natDegree] at hF
  rw [Fin.sum_univ_eq_sum_range (fun i => (F.coeff i : M) * (f.eval θ) ^ i) F.natDegree]
  rw [← hF, add_comm]
  congr 1
  · simp

theorem exists_inv_eq_eval_of_monic_relation (A : Subfield M) {y : M} (hy : y ≠ 0)
    (h : ∃ n, ∃ c : Fin n → M, (∀ i, c i ∈ A) ∧ y ^ n + ∑ i, c i * y ^ (i : ℕ) = 0) :
    ∃ U : M[X], (∀ i, U.coeff i ∈ A) ∧ y⁻¹ = U.eval y := by
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, (∃ c : Fin n → M, (∀ i, c i ∈ A) ∧
      y ^ n + ∑ i, c i * y ^ (i : ℕ) = 0) ∧ ∀ m < n, ¬ ∃ c : Fin m → M, (∀ i, c i ∈ A) ∧
      y ^ m + ∑ i, c i * y ^ (i : ℕ) = 0 := ⟨Nat.find h, Nat.find_spec h, fun m => Nat.find_min h⟩
  obtain ⟨c, hcA, hc⟩ := hn
  cases n with
  | zero => simp at hc
  | succ m =>
    set T := y ^ m + ∑ j : Fin m, c j.succ * y ^ (j : ℕ) with hT
    have hyT : y * T + c 0 = 0 := by
      rw [← hc, Fin.sum_univ_succ, hT, mul_add, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      ring_nf
    have hc0 : c 0 ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hyT
      have hT0 : T = 0 := (mul_eq_zero.1 hyT).resolve_left hy
      exact hmin m (Nat.lt_succ_self m) ⟨fun j => c j.succ, fun j => hcA _, hT0⟩
    refine ⟨C (-(c 0)⁻¹) * (X ^ m + ∑ j : Fin m, C (c j.succ) * X ^ (j : ℕ)), fun i => ?_, ?_⟩
    · rw [coeff_C_mul]
      refine A.mul_mem (A.neg_mem (A.inv_mem (hcA 0))) ?_
      exact (mem_lifts_subtype_iff A.toSubring).1
        (X_pow_add_sum_C_mul_X_pow_mem_lifts A.toSubring m _ fun j => hcA j.succ) i
    · rw [eval_mul, eval_C, eval_X_pow_add_sum_C_mul_X_pow, ← hT]
      symm
      refine eq_inv_of_mul_eq_one_left ?_
      have : T * y = - c 0 := by rw [mul_comm]; linear_combination hyT
      rw [mul_assoc, this]; field_simp

theorem exists_norm_mul_eval_sub_one_lt_one (E : Subfield M) {y : M} (hy : ‖y‖ = 1)
    (h : ∃ n, ∃ c : Fin n → M, (∀ i, c i ∈ integerRing E) ∧ ‖y ^ n + ∑ i, c i * y ^ (i : ℕ)‖ < 1) :
    ∃ U : M[X], CoeffsMemNormLE E 1 U ∧ ‖y * U.eval y - 1‖ < 1 := by
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, (∃ c : Fin n → M, (∀ i, c i ∈ integerRing E) ∧
      ‖y ^ n + ∑ i, c i * y ^ (i : ℕ)‖ < 1) ∧ ∀ m < n, ¬ ∃ c : Fin m → M, (∀ i, c i ∈ integerRing E) ∧
      ‖y ^ m + ∑ i, c i * y ^ (i : ℕ)‖ < 1 := ⟨Nat.find h, Nat.find_spec h, fun m => Nat.find_min h⟩
  obtain ⟨c, hcA, hc⟩ := hn
  cases n with
  | zero => simp at hc
  | succ m =>
    set T := y ^ m + ∑ j : Fin m, c j.succ * y ^ (j : ℕ) with hT
    have hyT : y ^ (m + 1) + ∑ i, c i * y ^ (i : ℕ) = y * T + c 0 := by
      rw [Fin.sum_univ_succ, hT, mul_add, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      ring_nf
    rw [hyT] at hc
    have hc0 : ‖c 0‖ = 1 := by
      refine le_antisymm (hcA 0).2 (not_lt.1 fun h0 => ?_)
      have : ‖y * T‖ < 1 := by
        have e : y * T = (y * T + c 0) - c 0 := by ring
        rw [e]; exact (norm_sub_le_max _ _).trans_lt (max_lt hc h0)
      rw [norm_mul, hy, one_mul] at this
      exact hmin m (Nat.lt_succ_self m) ⟨fun j => c j.succ, fun j => hcA _, this⟩
    have hc0' : c 0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hc0; exact zero_ne_one hc0
    refine ⟨C (-(c 0)⁻¹) * (X ^ m + ∑ j : Fin m, C (c j.succ) * X ^ (j : ℕ)), ?_, ?_⟩
    · have h1 : CoeffsMemNormLE E 1 (C (-(c 0)⁻¹)) := coeffsMemNormLE_C zero_le_one
        (E.neg_mem (E.inv_mem (hcA 0).1)) (by rw [norm_neg, norm_inv, hc0, inv_one])
      have h2 : CoeffsMemNormLE E 1 (X ^ m + ∑ j : Fin m, C (c j.succ) * X ^ (j : ℕ)) :=
        coeffsMemNormLE_one_iff_mem_lifts.2 (X_pow_add_sum_C_mul_X_pow_mem_lifts (integerRing E) m _ fun j => hcA j.succ)
      simpa using h1.mul zero_le_one zero_le_one h2
    · rw [eval_mul, eval_C, eval_X_pow_add_sum_C_mul_X_pow, ← hT]
      have : y * (-(c 0)⁻¹ * T) - 1 = -(c 0)⁻¹ * (y * T + c 0) := by field_simp; ring
      rw [this, norm_mul, norm_neg, norm_inv, hc0, inv_one, one_mul]
      exact hc

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields
