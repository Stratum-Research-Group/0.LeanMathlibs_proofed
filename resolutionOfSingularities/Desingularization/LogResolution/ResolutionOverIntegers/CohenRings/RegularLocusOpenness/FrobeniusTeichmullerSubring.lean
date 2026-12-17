import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LiftingSubring
open WittVector Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
variable {e : ℕ} (s : Fin e → R)

def ConstantCoeffSurjectiveOnSubrings : Prop := ∀ (L : ℕ) (c : R), ∃ b ∈ frobeniusTeichmullerSubring p s L, b.coeff 0 = c

def ConstantCoeffZeroDivisibleByP : Prop := ∀ n, ∀ x ∈ frobeniusTeichmullerSubring p s (n + 1), x.coeff 0 = 0 → ∃ z ∈ frobeniusTeichmullerSubring p s n, x = z * p

variable {s}

theorem teichmuller_pow_mul_pow_mem_subringAddIdeal (hC : ConstantCoeffSurjectiveOnSubrings (p := p) s) (L N k e' : ℕ) (c : R) (h : N ≤ k + e') :
    teichmuller p (c ^ p ^ e') * (p : WittVector p R) ^ k ∈ subringAddIdeal (frobeniusTeichmullerSubring p s L) (verschiebungIdeal p R (N + 1)) := by
  by_cases hk : N + 1 ≤ k
  · refine ⟨0, Subring.zero_mem _, ?_⟩
    rw [sub_zero]
    exact verschiebungIdeal_le_of_le hk (mul_p_pow_mem_verschiebungIdeal _ k)
  · set r := N - k with hr
    have hre : r ≤ e' := by omega
    obtain ⟨b, hb, hb0⟩ := hC L (c ^ p ^ (e' - r))
    have hpow : c ^ p ^ e' = (c ^ p ^ (e' - r)) ^ p ^ r := by
      rw [← pow_mul, ← pow_add]; congr 2; omega
    refine ⟨b ^ p ^ r * (p : WittVector p R) ^ k,
      Subring.mul_mem _ (Subring.pow_mem _ hb _) (Subring.pow_mem _ (natCast_mem (frobeniusTeichmullerSubring p s L) p) _), ?_⟩
    have h1 : b - teichmuller p (c ^ p ^ (e' - r)) ∈ verschiebungIdeal p R 1 := by
      rw [sub_mem_verschiebungIdeal_iff]
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [hb0]; rfl
    have h2 := mul_p_pow_mem_verschiebungIdeal_add (pow_p_pow_sub_mem_verschiebungIdeal_add le_rfl h1 r) k
    have h3 : 1 + r + k = N + 1 := by omega
    rw [h3] at h2
    rw [hpow, map_pow]
    have : teichmuller p (c ^ p ^ (e' - r)) ^ p ^ r * (p : WittVector p R) ^ k -
        b ^ p ^ r * (p : WittVector p R) ^ k =
        -((b ^ p ^ r - teichmuller p (c ^ p ^ (e' - r)) ^ p ^ r) * (p : WittVector p R) ^ k) := by ring
    rw [this]
    exact (verschiebungIdeal p R (N + 1)).neg_mem h2

theorem frobeniusPow_mul_pow_mem_subringAddIdeal (hC : ConstantCoeffSurjectiveOnSubrings (p := p) s) (L N : ℕ) : ∀ m j (w : WittVector p R), N ≤ m + j →
    frobeniusPow p R m w * (p : WittVector p R) ^ j ∈ subringAddIdeal (frobeniusTeichmullerSubring p s L) (verschiebungIdeal p R (N + 1)) := by
  intro m
  induction m with
  | zero =>
    intro j w h
    obtain ⟨w', hw⟩ := exists_eq_teichmuller_add_verschiebung w
    rw [frobeniusPow_zero, hw, add_mul]
    refine Subring.add_mem _ ?_ ?_
    · have := teichmuller_pow_mul_pow_mem_subringAddIdeal hC L N j 0 (w.coeff 0) (by omega)
      simpa using this
    · refine ⟨0, Subring.zero_mem _, ?_⟩
      rw [sub_zero]
      exact verschiebungIdeal_le_of_le (by omega) (mul_p_pow_mem_verschiebungIdeal_add (verschiebung_mem_verschiebungIdeal_one w') j)
  | succ m ih =>
    intro j w h
    obtain ⟨w', hw⟩ := exists_eq_teichmuller_add_verschiebung w
    rw [hw, map_add, add_mul, frobeniusPow_succ_verschiebung, frobeniusPow_teichmuller]
    refine Subring.add_mem _ (teichmuller_pow_mul_pow_mem_subringAddIdeal hC L N j (m + 1) _ (by omega)) ?_
    have := ih (j + 1) w' (by omega)
    rwa [pow_succ', ← mul_assoc] at this

theorem frobeniusTeichmullerSubring_le_subringAddIdeal (hC : ConstantCoeffSurjectiveOnSubrings (p := p) s) (n L : ℕ) : frobeniusTeichmullerSubring p s n ≤ subringAddIdeal (frobeniusTeichmullerSubring p s L) (verschiebungIdeal p R (n + 1)) := by
  refine le_trans (frobeniusTeichmullerSubring_le_closure s n) (Subring.closure_le.2 (Set.union_subset ?_ ?_))
  · rintro _ ⟨w, rfl⟩
    have := frobeniusPow_mul_pow_mem_subringAddIdeal hC L n n 0 w (by omega)
    simpa using this
  · rintro _ ⟨i, rfl⟩
    exact le_subringAddIdeal _ _ (teichmuller_mem_frobeniusTeichmullerSubring s L i)

theorem exists_seq_mem_frobeniusTeichmullerSubring (hC : ConstantCoeffSurjectiveOnSubrings (p := p) s) (b0 : WittVector p R) :
    ∃ f : ℕ → WittVector p R, f 0 = b0 ∧ (∀ n, 1 ≤ n → f n ∈ frobeniusTeichmullerSubring p s n) ∧
      ∀ n, f (n + 1) - f n ∈ verschiebungIdeal p R (n + 1) := by
  have step : ∀ n, ∀ b ∈ frobeniusTeichmullerSubring p s n, ∃ b' ∈ frobeniusTeichmullerSubring p s (n + 1), b' - b ∈ verschiebungIdeal p R (n + 1) := by
    intro n b hb
    obtain ⟨b', hb', h⟩ := frobeniusTeichmullerSubring_le_subringAddIdeal hC n (n + 1) hb
    refine ⟨b', hb', ?_⟩
    have : b' - b = -(b - b') := by ring
    rw [this]; exact neg_mem h
  choose g hg hgs using step
  let F : (n : ℕ) → {b : WittVector p R // b ∈ frobeniusTeichmullerSubring p s n} := fun n =>
    Nat.rec ⟨b0, Subring.mem_top _⟩ (fun n x => ⟨g n x.1 x.2, hg n x.1 x.2⟩) n
  refine ⟨fun n => (F n).1, rfl, fun n _ => (F n).2, fun n => hgs n (F n).1 (F n).2⟩

theorem exists_mem_liftingSubring_coeff_zero_eq (hC : ConstantCoeffSurjectiveOnSubrings (p := p) s) (c : R) : ∃ x ∈ liftingSubring p s, x.coeff 0 = c := by
  obtain ⟨f, hf0, hfB, hfs⟩ := exists_seq_mem_frobeniusTeichmullerSubring hC (teichmuller p c)
  obtain ⟨L, hL⟩ := exists_sub_mem_verschiebungIdeal_of_cauchy f (sub_mem_verschiebungIdeal_of_le_of_succ f hfs)
  refine ⟨L, mem_liftingSubring_iff s |>.2 (fun n => ?_), ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨f 0, Subring.mem_top _, hL 0⟩
    · exact ⟨f n, hfB n hn, hL n⟩
  · have := sub_mem_verschiebungIdeal_iff.1 (hL 0) 0 (Nat.zero_lt_one)
    rw [this, hf0]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift
