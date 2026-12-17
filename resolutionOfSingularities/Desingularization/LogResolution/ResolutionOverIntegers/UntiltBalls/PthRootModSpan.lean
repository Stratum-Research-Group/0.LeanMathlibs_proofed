import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerApproxRoot
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation

open WittVector Finset Polynomial NNReal

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem eq_zero_of_forall_teichmuller_pow_dvd (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V)
    (ξ : WittVector p O)
    (hξ : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (a : O) (ha : V.v a < 1) (x : WittVector p O)
    (h : ∀ k, ∃ m : WittVector p O ⧸ Ideal.span {ξ},
      Ideal.Quotient.mk (Ideal.span {ξ}) x =
        Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p a) ^ k * m) :
    Ideal.Quotient.mk (Ideal.span {ξ}) x = 0 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hN ξ hξ
  have hle : ∀ k, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ V.v a ^ k := by
    intro k
    obtain ⟨m, hm⟩ := h k
    obtain ⟨M, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [← map_pow V.v, h4]
    have hd : x - WittVector.teichmuller p (a ^ k) * M ∈ Ideal.span {ξ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, map_pow, hm, sub_self]
    have e : x = WittVector.teichmuller p (a ^ k) * M
        + (x - WittVector.teichmuller p (a ^ k) * M) := by ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.span_mono (Set.singleton_subset_iff.2 (by simp)) hd)
  have h0 : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = 0 := by
    by_contra hne
    have hpos : 0 < Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := pos_iff_ne_zero.2 hne
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one hpos ha
    exact absurd (hle k) (not_le.2 hk)
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((h5 x).1 h0)

theorem exists_pow_prime_eq (c : O) : ∃ σ : O, σ ^ p = c := by
  obtain ⟨σ, hσ⟩ := surjective_frobenius O p c
  exact ⟨σ, by rw [← hσ, frobenius_def]⟩

theorem exists_approx_pth_root_mod_span (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (ξ : WittVector p O) (a : O)
    (w : WittVector p O) (hw : IsUnit w)
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w) (U : WittVector p O) (θ : O)
    (hθ : θ ^ (p - 1) = a) :
    ∃ (z m : WittVector p O ⧸ Ideal.span {ξ}), z ^ p - Ideal.Quotient.mk _ U =
      (p : WittVector p O ⧸ Ideal.span {ξ}) *
        Ideal.Quotient.mk _ (WittVector.teichmuller p (θ ^ p)) * m := by
  set φ := Ideal.Quotient.mk (Ideal.span {ξ}) with hφ
  have h2p : 2 ≤ p := hp.out.two_le
  obtain ⟨-, hμ⟩ := teichmuller_eq_mul_and_natCast_eq_mul_mod_span ξ a w hw hξ
  set μ := -(φ (↑hw.unit⁻¹ : WittVector p O))
  obtain ⟨m, hm⟩ := exists_sub_teichmuller_coeff_zero_eq_mul U
  obtain ⟨σ0, hσ0⟩ := exists_pow_prime_eq (p := p) (U.coeff 0)
  obtain ⟨σ, hσ⟩ := exists_pow_prime_eq (p := p) a
  set s1 := φ (WittVector.teichmuller p σ)
  have hs1 : s1 ^ p = φ (WittVector.teichmuller p a) := by rw [← map_pow, ← map_pow, hσ]
  have hpp : p = p - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hps : s1 ^ (p - 1) * s1 = s1 ^ p := by rw [← pow_succ]; congr 1; omega
  have hq1 : (p : WittVector p O ⧸ Ideal.span {ξ}) = s1 ^ (p - 1) * (s1 * μ) := by
    rw [hμ, ← hs1, ← hps]; ring
  have hz0 : φ (WittVector.teichmuller p σ0) ^ p - φ U = s1 ^ p * (-(μ * φ m)) := by
    rw [← map_pow, ← map_pow, hσ0, hs1]
    have := congrArg φ hm
    rw [map_sub, map_mul, map_natCast, hμ] at this
    linear_combination (-1 : WittVector p O ⧸ Ideal.span {ξ}) * this
  obtain ⟨r1, m1, h1⟩ := exists_teichmuller_approx_pow_sub_eq V hAC ξ _ _ _ _ _ hq1 hz0
  set s2 := φ (WittVector.teichmuller p θ)
  have hs2 : s2 ^ (p - 1) = φ (WittVector.teichmuller p a) := by
    rw [← map_pow, ← map_pow, hθ]
  have hq2 : (p : WittVector p O ⧸ Ideal.span {ξ}) = s2 ^ (p - 1) * μ := by rw [hμ, hs2]
  have hsq : φ (WittVector.teichmuller p a) ^ 2 = s2 ^ p * s2 ^ (p - 2) := by
    rw [← hs2, ← pow_mul, ← pow_add]; congr 1; omega
  have hz1 : (φ (WittVector.teichmuller p σ0) + s1 * φ (WittVector.teichmuller p r1)) ^ p
      - φ U = s2 ^ p * (s2 ^ (p - 2) * μ * m1) := by
    rw [h1, hs1, hμ]
    linear_combination (μ * m1) * hsq
  obtain ⟨r2, m2, h2⟩ := exists_teichmuller_approx_pow_sub_eq V hAC ξ _ _ _ _ _ hq2 hz1
  refine ⟨φ (WittVector.teichmuller p σ0) + s1 * φ (WittVector.teichmuller p r1)
    + s2 * φ (WittVector.teichmuller p r2), m2, ?_⟩
  rw [h2, map_pow, map_pow]
  ring

theorem exists_pth_root_mod_span_of_isUnit (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittIsAdicComplete V) (hN : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (ξ : WittVector p O)
    (hξd : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (a : O) (w : WittVector p O) (hw : IsUnit w)
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w) (ha0 : a ≠ 0)
    (ha : V.v a < 1) (U : WittVector p O) (hU : IsUnit U) :
    ∃ X : WittVector p O,
      Ideal.Quotient.mk (Ideal.span {ξ}) X ^ p = Ideal.Quotient.mk (Ideal.span {ξ}) U := by
  set φ := Ideal.Quotient.mk (Ideal.span {ξ}) with hφ
  have h2p : 2 ≤ p := hp.out.two_le
  obtain ⟨-, hμ⟩ := teichmuller_eq_mul_and_natCast_eq_mul_mod_span ξ a w hw hξ
  have := nontrivial V
  obtain ⟨θ, hθ⟩ := hAC (X ^ (p - 1) - C a) (monic_X_pow_sub_C a (by omega))
    (by rw [natDegree_X_pow_sub_C]; omega)
  have hθ' : θ ^ (p - 1) = a := by
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hθ; exact hθ
  obtain ⟨z, m2, hz⟩ := exists_approx_pth_root_mod_span V hAC ξ a w hw hξ U θ hθ'
  obtain ⟨X0, hX0⟩ := Ideal.Quotient.mk_surjective z
  have hτ1 : a ∣ θ ^ p := ⟨θ, by rw [← hθ', ← pow_succ]; congr 1; omega⟩
  have hτ2 : a ^ 2 ∣ (θ ^ p) ^ (p - 1) := by
    rw [← pow_mul, mul_comm, pow_mul, hθ']; exact pow_dvd_pow a h2p
  have hy : φ U * φ (↑hU.unit⁻¹ : WittVector p O) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  have hstep : ∀ (k : ℕ) (X : WittVector p O), (∃ e, φ X ^ p - φ U =
      (p : WittVector p O ⧸ Ideal.span {ξ}) * φ (WittVector.teichmuller p (θ ^ p * a ^ k)) * e) →
      ∃ S : WittVector p O, ∃ e,
        φ (X + WittVector.teichmuller p (θ ^ p * a ^ k) * S) ^ p - φ U =
        (p : WittVector p O ⧸ Ideal.span {ξ}) *
          φ (WittVector.teichmuller p (θ ^ p * a ^ (k + 1))) * e := by
    rintro k X ⟨e, he⟩
    obtain ⟨S, e', h'⟩ := exists_newton_step_lift_mod_span ξ a (θ ^ p * a ^ k) w hw hξ _ _ hy X e he
      (dvd_mul_of_dvd_left hτ1 _) (by rw [mul_pow]; exact dvd_mul_of_dvd_left hτ2 _)
    exact ⟨S, e', by rw [pow_succ, ← mul_assoc]; exact h'⟩
  choose! S hS using hstep
  let f : ℕ → WittVector p O := fun k =>
    Nat.rec X0 (fun k X => X + WittVector.teichmuller p (θ ^ p * a ^ k) * S k X) k
  have hf1 : ∀ k, f (k + 1) = f k + WittVector.teichmuller p (θ ^ p * a ^ k) * S k (f k) :=
    fun k => rfl
  have hfP : ∀ k, ∃ e, φ (f k) ^ p - φ U =
      (p : WittVector p O ⧸ Ideal.span {ξ}) *
        φ (WittVector.teichmuller p (θ ^ p * a ^ k)) * e := by
    intro k
    induction k with
    | zero => exact ⟨m2, by rw [pow_zero, mul_one]; exact (hX0 ▸ hz)⟩
    | succ k ih => rw [hf1]; exact hS k _ ih
  have hd : ∀ k, f (k + 1) - f k ∈ (Ideal.span {WittVector.teichmuller p a}) ^ id k := by
    intro k
    rw [hf1, add_sub_cancel_left, id, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨WittVector.teichmuller p (θ ^ p) * S k (f k), by simp only [map_mul, map_pow]; ring⟩
  obtain ⟨L, hL⟩ := exists_limit_of_isPrecomplete _ (hA a ha0 ha).toIsPrecomplete f (sub_mem_pow_of_monotone_of_succ_sub_mem _ id monotone_id f hd)
  refine ⟨L, ?_⟩
  have hzero : φ (L ^ p - U) = 0 := by
    refine eq_zero_of_forall_teichmuller_pow_dvd V hN ξ hξd a ha _ (fun k => ?_)
    obtain ⟨e, he⟩ := hfP k
    have hk := hL k
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hk
    obtain ⟨M, hM⟩ := hk
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (φ L) (φ (f k)) p
    have hLf : φ L - φ (f k) = φ (WittVector.teichmuller p a) ^ k * (-(φ M)) := by
      have := congrArg φ hM
      rw [map_mul, map_pow, map_sub] at this
      linear_combination this
    have hK : φ (WittVector.teichmuller p (θ ^ p * a ^ k)) =
        φ (WittVector.teichmuller p θ) ^ p * φ (WittVector.teichmuller p a) ^ k := by
      simp only [map_mul, map_pow]
    refine ⟨(-(φ M)) * c + φ (WittVector.teichmuller p a) *
      (-(φ (↑hw.unit⁻¹ : WittVector p O))) * φ (WittVector.teichmuller p θ) ^ p * e, ?_⟩
    rw [map_sub, map_pow]
    linear_combination hc + he + c * hLf +
      (φ (WittVector.teichmuller p θ) ^ p * φ (WittVector.teichmuller p a) ^ k * e) * hμ +
      ((p : WittVector p O ⧸ Ideal.span {ξ}) * e) * hK
  rw [map_sub, map_pow, sub_eq_zero] at hzero
  exact hzero

theorem exists_pth_root_mod_span (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittIsAdicComplete V) (hN : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hNF : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm V)
    (ξ : WittVector p O)
    (hξd : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (a : O) (w : WittVector p O) (hw : IsUnit w)
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w)
    (ha0 : a ≠ 0) (ha : V.v a < 1) (x : WittVector p O) :
    ∃ X : WittVector p O,
      Ideal.Quotient.mk (Ideal.span {ξ}) X ^ p = Ideal.Quotient.mk (Ideal.span {ξ}) x := by
  obtain ⟨c, u, hu, hxu⟩ := hNF ξ hξd x
  obtain ⟨Xu, hXu⟩ := exists_pth_root_mod_span_of_isUnit V hAC hA hN ξ hξd a w hw hξ ha0 ha u hu
  obtain ⟨σ, hσ⟩ := exists_pow_prime_eq (p := p) c
  refine ⟨WittVector.teichmuller p σ * Xu, ?_⟩
  have h0 : Ideal.Quotient.mk (Ideal.span {ξ}) x =
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p c) *
        Ideal.Quotient.mk (Ideal.span {ξ}) u := by
    rw [← map_mul]; exact Ideal.Quotient.eq.2 hxu
  rw [map_mul, mul_pow, hXu, ← map_pow, ← map_pow, hσ, h0]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation
