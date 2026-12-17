import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PthRootModSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open WittVector Finset Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace PthRootApproximation

theorem dvd_sub_of_teichmuller_congr (ξ : WittVector p O) (a : O) (w : WittVector p O)
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w) (u v : O)
    (k : WittVector p O ⧸ Ideal.span {ξ})
    (h : Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p u) -
        Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p v) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p a) * k) : a ∣ u - v := by
  obtain ⟨K, rfl⟩ := Ideal.Quotient.mk_surjective k
  rw [← map_sub, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton'] at h
  obtain ⟨t, ht⟩ := h
  have h0 := congrArg WittVector.constantCoeff ht
  have hc : ∀ c : O, WittVector.constantCoeff (WittVector.teichmuller p c) = c := fun c => by
    rw [WittVector.constantCoeff_apply, teichmuller_coeff_zero]
  rw [hξ, map_mul, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
    map_sub, map_sub, map_mul, hc, hc, hc] at h0
  exact ⟨WittVector.constantCoeff t + WittVector.constantCoeff K, by linear_combination -h0⟩

theorem exists_pow_prime_pow_eq (c : O) : ∀ n : ℕ, ∃ γ : O, γ ^ (p ^ n) = c := by
  intro n
  induction n with
  | zero => exact ⟨c, by simp⟩
  | succ n ih =>
    obtain ⟨γ, hγ⟩ := ih
    obtain ⟨δ, hδ⟩ := exists_pow_prime_eq (p := p) γ
    exact ⟨δ, by rw [pow_succ', pow_mul, hδ, hγ]⟩

end PthRootApproximation

theorem sharpSurjectiveOfAlgClosed_of_wittIsAdicComplete (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hA : WittIsAdicComplete V)
    (hNF : UntiltNormalForm V) : SharpSurjectiveOfAlgClosed V := by
  intro hAC ξ hξd x
  obtain ⟨a, w, ha, hw, hξ⟩ := hξd
  by_cases ha0 : a = 0
  · refine ⟨x.coeff 0, ?_⟩
    obtain ⟨m, hm⟩ := exists_sub_teichmuller_coeff_zero_eq_mul x
    rw [hm, Ideal.mem_span_singleton']
    refine ⟨↑hw.unit⁻¹ * m, ?_⟩
    rw [hξ, ha0, teichmuller_zero, zero_add]
    linear_combination ((p : WittVector p O) * m) * hw.val_inv_mul
  have hξd : IsDistinguished V ξ := ⟨a, w, ha, hw, hξ⟩
  set φ := Ideal.Quotient.mk (Ideal.span {ξ}) with hφ
  obtain ⟨-, hμ⟩ := teichmuller_eq_mul_and_natCast_eq_mul_mod_span ξ a w hw hξ
  set α := φ (WittVector.teichmuller p a) with hα
  set μ := -(φ (↑hw.unit⁻¹ : WittVector p O)) with hμdef
  have hroot := exists_pth_root_mod_span V hAC hA hN hNF ξ hξd a w hw hξ ha0 ha
  choose Rt hRt using hroot
  let Z : ℕ → WittVector p O := fun n => Nat.rec x (fun _ X => Rt X) n
  have hZ1 : ∀ n, φ (Z (n + 1)) ^ p = φ (Z n) := fun n => hRt (Z n)
  have hZpow : ∀ n, φ (Z n) ^ (p ^ n) = φ x := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_one]; rfl
    | succ n ih => rw [pow_succ', pow_mul, hZ1, ih]
  have hZc : ∀ n, ∃ m, φ (Z n) - φ (WittVector.teichmuller p ((Z n).coeff 0)) = α * m := by
    intro n
    obtain ⟨m, hm⟩ := exists_sub_teichmuller_coeff_zero_eq_mul (Z n)
    refine ⟨μ * φ m, ?_⟩
    have := congrArg φ hm
    rw [map_sub, map_mul, map_natCast, hμ] at this
    linear_combination this
  have hcc : ∀ n, a ∣ (Z (n + 1)).coeff 0 ^ p - (Z n).coeff 0 := by
    intro n
    obtain ⟨m1, h1⟩ := hZc (n + 1)
    obtain ⟨m0, h0⟩ := hZc n
    obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow
      (φ (WittVector.teichmuller p ((Z (n + 1)).coeff 0))) (φ (Z (n + 1))) p
    refine dvd_sub_of_teichmuller_congr ξ a w hξ _ _ (-(m1) * k + m0) ?_
    rw [map_pow, map_pow]
    linear_combination hk + hZ1 n + h0 - k * h1
  let f : ℕ → O := fun n => (Z n).coeff 0 ^ (p ^ n)
  have hdd : ∀ k, f (k + 1) - f k ∈ (Ideal.span {a}) ^ (p ^ k) := by
    intro k
    show (Z (k + 1)).coeff 0 ^ (p ^ (k + 1)) - (Z k).coeff 0 ^ (p ^ k) ∈ _
    rw [pow_succ', pow_mul, ← sub_pow_char_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton.2 (hcc k)) _
  have hmono : Monotone (fun k => p ^ k) := fun _ _ h => Nat.pow_le_pow_right hp.out.pos h
  have htele := sub_mem_pow_of_monotone_of_succ_sub_mem _ (fun k => p ^ k) hmono f hdd
  have hle : ∀ m, m ≤ p ^ m := fun m => (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨L, hL⟩ := exists_limit_of_isPrecomplete _ (V.complete a ha0 ha).toIsPrecomplete f
    (fun m n hmn => Ideal.pow_le_pow_right (hle m) (htele m n hmn))
  have hLd : ∀ n, L - f n ∈ (Ideal.span {a}) ^ (p ^ n) := by
    intro n
    have e : L - f n = (f (p ^ n) - f n) - (f (p ^ n) - L) := by ring
    rw [e]
    exact Ideal.sub_mem _ (htele n (p ^ n) (hle n)) (hL (p ^ n))
  refine ⟨L, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine eq_zero_of_forall_teichmuller_pow_dvd V hN ξ hξd a ha _ (fun n => ?_)
  obtain ⟨γ, hγ⟩ := exists_pow_prime_pow_eq L n
  have hγc : a ∣ γ - (Z n).coeff 0 := by
    have hmem := hLd n
    change L - (Z n).coeff 0 ^ (p ^ n) ∈ _ at hmem
    rw [← hγ, ← sub_pow_char_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hv : V.v (γ - (Z n).coeff 0) ^ (p ^ n) ≤ V.v a ^ (p ^ n) := by
      rw [← map_pow, ← map_pow, hk, map_mul]
      exact mul_le_of_le_one_right zero_le (V.le_one k)
    exact V.dvd_of_le _ _ (le_of_pow_le_pow_left₀ (pow_ne_zero _ hp.out.ne_zero) zero_le hv)
  obtain ⟨k, hk⟩ := hγc
  have hTγ : ∃ m, φ (WittVector.teichmuller p γ) -
      φ (WittVector.teichmuller p ((Z n).coeff 0)) = α * m := by
    obtain ⟨m, hm⟩ := exists_sub_teichmuller_coeff_zero_eq_mul
      (WittVector.teichmuller p γ - WittVector.teichmuller p ((Z n).coeff 0))
    have h0 : (WittVector.teichmuller p γ -
        WittVector.teichmuller p ((Z n).coeff 0)).coeff 0 = γ - (Z n).coeff 0 := by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply, teichmuller_coeff_zero, teichmuller_coeff_zero]
    rw [h0, hk, map_mul] at hm
    refine ⟨φ (WittVector.teichmuller p k) + μ * φ m, ?_⟩
    have := congrArg φ hm
    simp only [map_sub, map_mul, map_natCast] at this
    rw [hμ] at this
    linear_combination this
  obtain ⟨m3, h3⟩ := hTγ
  obtain ⟨m0, h0⟩ := hZc n
  obtain ⟨m', hm'⟩ := exists_pow_prime_pow_sub_pow_eq_mul hp.out α μ hμ (φ (Z n)) (φ (WittVector.teichmuller p γ))
    (m0 - m3) (by linear_combination h0 - h3) n
  refine ⟨α * m', ?_⟩
  rw [map_sub, ← hZpow n, ← hγ, map_pow, map_pow]
  linear_combination hm'

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
