import Desingularization.LogResolution.ContractionFlows.CoeffWeightedTendstoZero
open PowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

theorem le_rpow_inv_of_pow_le {x A : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : N ≠ 0) (h : x ^ N ≤ A) :
    x ≤ A ^ ((N : ℝ)⁻¹) := by
  rw [← Real.pow_rpow_inv_natCast hx hN]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

noncomputable def frobeniusPowSubChain (f : ℕ → P) : ℕ → P
  | 0 => 0
  | j + 1 => frobeniusPowSubChain f j ^ p - f (j + 1)

theorem exists_norm_pow_add_frobeniusPowSubChain_le [IsAlgClosed P] (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {A : ℝ} (hA : 1 ≤ A)
    (f : ℕ → P) (hf : ∀ j, ‖f j‖ ≤ A) : ∃ c : P, ∀ j, ‖c ^ p ^ j + frobeniusPowSubChain p f j‖ ≤ A := by
  have hpos := hp.out.pos
  have ht : ∀ j, ∃ t : P, t ^ p ^ j = -frobeniusPowSubChain p f j := fun j =>
    IsAlgClosed.exists_pow_nat_eq _ (pow_pos hpos j)
  choose t ht using ht
  set ρ : ℕ → ℝ := fun j => A ^ (((p ^ j : ℕ) : ℝ)⁻¹) with hρdef
  have hρ : ∀ j, ρ j ^ (p ^ j) = A := fun j =>
    Real.rpow_inv_natCast_pow (by linarith) (pow_ne_zero _ hpos.ne')
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => Real.rpow_nonneg (by linarith) _
  have hρanti : Antitone ρ := by
    apply antitone_nat_of_succ_le
    intro j
    apply Real.rpow_le_rpow_of_exponent_le hA
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.pow_le_pow_right hpos (Nat.le_succ j)
  have hstep : ∀ j, ‖t (j + 1) - t j‖ ≤ ρ (j + 1) := by
    intro j
    apply le_rpow_inv_of_pow_le (norm_nonneg _) (pow_ne_zero _ hpos.ne')
    rw [← norm_pow, sub_pow_char_pow, ht, pow_succ, pow_mul, ht, neg_pow, neg_one_pow_char]
    simp only [frobeniusPowSubChain]
    have : -(frobeniusPowSubChain p f j ^ p - f (j + 1)) - -1 * frobeniusPowSubChain p f j ^ p = f (j + 1) := by ring
    rw [this]; exact hf _
  have hdist : ∀ i k, ‖t (i + k) - t i‖ ≤ ρ i := by
    intro i k
    induction k with
    | zero => simp [hρ0]
    | succ k ih =>
      have e : t (i + (k + 1)) - t i = (t (i + k + 1) - t (i + k)) + (t (i + k) - t i) := by
        rw [← add_assoc]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      exact (hstep _).trans (hρanti (by omega))
  obtain ⟨c, hc⟩ := hsph (Set.range fun j => (t j, ρ j)) (Set.range_nonempty _) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨t (max i j), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have := hdist i (max i j - i); rwa [Nat.add_sub_cancel' (le_max_left i j)] at this
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have := hdist j (max i j - j); rwa [Nat.add_sub_cancel' (le_max_right i j)] at this)
  refine ⟨c, fun j => ?_⟩
  have hcj : ‖c - t j‖ ≤ ρ j := by
    have := Set.mem_iInter₂.1 hc _ ⟨j, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have e : c ^ p ^ j + frobeniusPowSubChain p f j = (c - t j) ^ p ^ j := by
    rw [sub_pow_char_pow, ht]; ring
  rw [e, norm_pow, ← hρ j]
  exact pow_le_pow_left₀ (norm_nonneg _) hcj _

theorem artinSchreierSolutionCoeff_mul_prime_pow (F : ℕ → P) (c : ℕ → P) (K : ℕ → P)
    (hK : ∀ n, 0 < n → K n = if p ∣ n then F n else -c n) {m : ℕ} (hm : ¬ p ∣ m) (hm0 : 0 < m) :
    ∀ j, artinSchreierSolutionCoeff p K 0 (m * p ^ j) = c m ^ p ^ j + frobeniusPowSubChain p (fun j => F (m * p ^ j)) j := by
  intro j
  induction j with
  | zero =>
    simp only [pow_zero, mul_one, pow_one, frobeniusPowSubChain, add_zero]
    rw [artinSchreierSolutionCoeff_of_pos p K 0 hm0, if_neg hm, hK m hm0, if_neg hm]; ring
  | succ j ih =>
    have hpos : 0 < m * p ^ (j + 1) := Nat.mul_pos hm0 (pow_pos hp.out.pos _)
    have hdvd : p ∣ m * p ^ (j + 1) := Dvd.dvd.mul_left (dvd_pow_self p (Nat.succ_ne_zero j)) m
    rw [artinSchreierSolutionCoeff_of_pos p K 0 hpos, if_pos hdvd, hK _ hpos, if_pos hdvd]
    have hdiv : m * p ^ (j + 1) / p = m * p ^ j := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.out.pos]
    rw [hdiv, ih, _root_.add_pow_char, ← pow_mul, ← pow_succ]
    simp only [frobeniusPowSubChain]; ring

theorem exists_eq_C_add_pow_sub_self_add_of_norm_le [IsAlgClosed P] (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {A : ℝ} (hA : 1 ≤ A)
    (F : PowerSeries P) (hF : ∀ n, ‖coeff n F‖ ≤ A) :
    ∃ g G : PowerSeries P, F = C (constantCoeff F) + (g ^ p - g) + G ∧ (∀ n, ‖coeff n g‖ ≤ A) ∧
      (∀ n, ‖coeff n G‖ ≤ A) ∧ (∀ n, p ∣ n → coeff n G = 0) := by
  have hc : ∀ m, ∃ c : P, ∀ j, ‖c ^ p ^ j + frobeniusPowSubChain p (fun j => coeff (m * p ^ j) F) j‖ ≤ A :=
    fun m => exists_norm_pow_add_frobeniusPowSubChain_le p hsph hA _ fun j => hF _
  choose c hc using hc
  set Gc : ℕ → P := fun n => if p ∣ n then 0 else coeff n F + c n with hGc
  set K : ℕ → P := fun n => if n = 0 then 0 else coeff n F - Gc n with hKdef
  have hK : ∀ n, 0 < n → K n = if p ∣ n then coeff n F else -c n := by
    intro n hn
    simp only [K, Gc, if_neg hn.ne']
    split_ifs <;> ring
  have hcn : ∀ n, ‖c n‖ ≤ A := fun n => by simpa [frobeniusPowSubChain] using hc n 0
  refine ⟨mk (artinSchreierSolutionCoeff p K 0), mk Gc, ?_, ?_, ?_, ?_⟩
  · have e := mk_artinSchreierSolutionCoeff_pow_sub_self p K 0 (by simp [K, hp.out.ne_zero])
    rw [e]
    ext n
    simp only [map_add, coeff_C, coeff_mk, K, Gc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_neg hn.ne', if_neg hn.ne']; ring
  · intro n
    rw [coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [artinSchreierSolutionCoeff_zero, norm_zero]; linarith
    · obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.one_lt.ne'
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [mul_comm, artinSchreierSolutionCoeff_mul_prime_pow p (fun n => coeff n F) c K hK hm hm0 e]
      exact hc m e
  · intro n
    simp only [coeff_mk, Gc]
    split_ifs
    · rw [norm_zero]; linarith
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF n) (hcn n))
  · intro n hn
    simp [Gc, hn]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
