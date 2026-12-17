import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TaylorHom
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Finset.HasAntidiagonal

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma one_add_X_pow_char (N : ℕ) :
    (1 + Polynomial.X : Polynomial R) ^ p ^ N = 1 + Polynomial.X ^ p ^ N := by
  rw [add_pow_char_pow, one_pow]

lemma choose_char_one (N a b : ℕ) (hb : b < p ^ N) : ((a * p ^ N + b).choose b : R) = 1 := by
  have h1 : (1 + Polynomial.X : Polynomial R) ^ (a * p ^ N + b) =
      (1 + Polynomial.X ^ p ^ N) ^ a * (1 + Polynomial.X) ^ b := by
    rw [pow_add, mul_comm a, pow_mul, one_add_X_pow_char]
  obtain ⟨G, hG⟩ : (Polynomial.X ^ p ^ N : Polynomial R) ∣ (1 + Polynomial.X ^ p ^ N) ^ a - 1 := by
    have := sub_dvd_pow_sub_pow (1 + Polynomial.X ^ p ^ N : Polynomial R) 1 a
    simpa using this
  have h2 : (1 + Polynomial.X ^ p ^ N : Polynomial R) ^ a = 1 + Polynomial.X ^ p ^ N * G := by
    rw [← hG]; ring
  have := congrArg (fun F => Polynomial.coeff F b) h1
  simp only [Polynomial.coeff_one_add_X_pow] at this
  rw [this, h2, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow, mul_assoc,
    Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  simp

lemma choose_char_succ (N k : ℕ) : (((k + 1) * p ^ N).choose (p ^ N) : R) = k + 1 := by
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have h1 : (1 + Polynomial.X : Polynomial R) ^ ((k + 1) * p ^ N) =
      Polynomial.expand R (p ^ N) ((1 + Polynomial.X) ^ (k + 1)) := by
    rw [mul_comm, pow_mul, one_add_X_pow_char]; simp
  have := congrArg (fun F => Polynomial.coeff F (p ^ N)) h1
  simp only [Polynomial.coeff_one_add_X_pow] at this
  rw [this]
  have h3 := Polynomial.coeff_expand_mul (R := R) hq ((1 + Polynomial.X) ^ (k + 1)) 1
  rw [one_mul] at h3
  rw [h3, Polynomial.coeff_one_add_X_pow]
  simp
end

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}
  {p : ℕ} [Fact p.Prime] [CharP P p]

lemma mem_ker_of_partialDeriv {i : Fin j} {q : ℕ} {f : series j P} (hf : Annihilates T i q f) {n : ℕ} (h0 : 0 < n) (hn : n < q) :
    divisor T i n f = 0 := hf n h0 hn

section
variable {β : Fin j → series j P} (hT : IsBoundedTaylorSeries β T) (huniq : ∀ T', IsBoundedTaylorSeries β T' → T' = T) [Infinite P]
include hT huniq

lemma partialDeriv_iterate (i : Fin j) (N k : ℕ) (f : series j P) :
    (divisor T i (p ^ N))^[k] f = (k.factorial : P) • divisor T i (k * p ^ N) f := by
  induction k with
  | zero => simp [partialDeriv_zero_index hT.1]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, partialDeriv_smul, partialDeriv_partialDeriv hT huniq, smul_smul,
      show p ^ N + k * p ^ N = (k + 1) * p ^ N by ring, choose_char_succ, Nat.factorial_succ]
    congr 1; push_cast; ring

lemma partialDeriv_iterate_char (i : Fin j) (N : ℕ) (f : series j P) : (divisor T i (p ^ N))^[p] f = 0 := by
  rw [partialDeriv_iterate hT huniq, (CharP.cast_eq_zero_iff P p _).2
    (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl), zero_smul]

lemma mem_ker_partialDeriv (i : Fin j) (N : ℕ) (f : series j P) (hf : Annihilates T i (p ^ N) f) :
    Annihilates T i (p ^ N) (divisor T i (p ^ N) f) := by
  intro n hn0 hn
  show divisor T i n _ = 0
  have h1 := partialDeriv_partialDeriv hT huniq i (p ^ N) n f
  rw [mem_ker_of_partialDeriv hf hn0 hn, partialDeriv_zero, add_comm] at h1
  have h2 := partialDeriv_partialDeriv hT huniq i n (p ^ N) f
  have hc : ((n + p ^ N).choose n : P) = 1 := by
    have := choose_char_one (R := P) N 1 n hn; rwa [one_mul, add_comm] at this
  have hc' : ((n + p ^ N).choose (p ^ N) : P) = 1 := by
    rw [← Nat.choose_symm_add]; exact hc
  show divisor T i n (divisor T i (p ^ N) f) = 0
  rw [h2, hc, one_smul]
  rw [hc', one_smul] at h1
  exact h1.symm

lemma mem_ker_succ (i : Fin j) (N : ℕ) (f : series j P) (hf : Annihilates T i (p ^ N) f) (h0 : divisor T i (p ^ N) f = 0) :
    Annihilates T i (p ^ (N + 1)) f := by
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  intro n hn0 hn
  show divisor T i n _ = 0
  have hn' : n = n / p ^ N * p ^ N + n % p ^ N := by rw [Nat.div_add_mod']
  have ha : n / p ^ N < p := by
    rw [Nat.div_lt_iff_lt_mul hq]; rw [pow_succ] at hn; linarith
  have hb : n % p ^ N < p ^ N := Nat.mod_lt _ hq
  by_cases hb0 : n % p ^ N = 0
  · have ha0 : 0 < n / p ^ N := by
      rcases Nat.eq_zero_or_pos (n / p ^ N) with h | h
      · rw [h, hb0] at hn'; omega
      · exact h
    have h1 := partialDeriv_iterate hT huniq i N (n / p ^ N) f
    obtain ⟨c, hc⟩ : ∃ c, n / p ^ N = c + 1 := ⟨n / p ^ N - 1, by omega⟩
    rw [hc, Function.iterate_succ_apply, h0, Function.iterate_fixed (partialDeriv_zero i _) c, ← hc] at h1
    have hfac : ((n / p ^ N).factorial : P) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff P p, hp.dvd_factorial]; omega
    have := (smul_eq_zero.1 h1.symm).resolve_left hfac
    rw [hn']; rw [hb0, add_zero]; exact this
  · have h1 := partialDeriv_partialDeriv hT huniq i (n / p ^ N * p ^ N) (n % p ^ N) f
    rw [mem_ker_of_partialDeriv hf (Nat.pos_of_ne_zero hb0) hb, partialDeriv_zero, Nat.choose_symm_add, ← hn'] at h1
    have hc := choose_char_one (R := P) N (n / p ^ N) (n % p ^ N) hb
    rw [← hn'] at hc
    rw [hc, one_smul] at h1
    exact h1.symm

lemma mem_ker_of_succ (i : Fin j) (N : ℕ) (f : series j P) (hf : Annihilates T i (p ^ (N + 1)) f) :
    Annihilates T i (p ^ N) f ∧ divisor T i (p ^ N) f = 0 := by
  have hp := (Fact.out : p.Prime)
  have hlt : p ^ N < p ^ (N + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact ⟨fun n h0 hn => hf n h0 (by omega), hf _ (pow_pos hp.pos N) hlt⟩
end

lemma mem_ker_pow_self (i : Fin j) (N : ℕ) (f : series j P) : Annihilates T i (p ^ N) (f ^ p ^ N) := by
  intro n hn0 hn
  show divisor T i n _ = 0
  exact partialDeriv_pow_pow_of_ne i N n f (fun h => by
    have := Nat.le_of_dvd hn0 h; omega)

lemma mem_ker_pow_char (i : Fin j) (N : ℕ) (f : series j P) (hf : Annihilates T i (p ^ N) f) :
    Annihilates T i (p ^ (N + 1)) (f ^ p) := by
  have hp := (Fact.out : p.Prime)
  intro n hn0 hn
  show divisor T i n _ = 0
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have h := partialDeriv_pow_pow (T := T) i 1 m f
    rw [pow_one] at h
    rw [h, mem_ker_of_partialDeriv hf (by rcases Nat.eq_zero_or_pos m with h | h <;> simp_all)
      (by rw [pow_succ] at hn; nlinarith [hp.pos]), zero_pow hp.ne_zero]
  · have h := partialDeriv_pow_pow_of_ne (T := T) i 1 n f (by rwa [pow_one])
    rwa [pow_one] at h

lemma mem_ker_add (i : Fin j) (q : ℕ) {f g : series j P} (hf : Annihilates T i q f) (hg : Annihilates T i q g) :
    Annihilates T i q (f + g) := fun n h0 hn => by
  show divisor T i n (f + g) = 0; rw [partialDeriv_add, mem_ker_of_partialDeriv hf h0 hn, mem_ker_of_partialDeriv hg h0 hn, add_zero]

lemma mem_ker_sub (i : Fin j) (q : ℕ) {f g : series j P} (hf : Annihilates T i q f) (hg : Annihilates T i q g) :
    Annihilates T i q (f - g) := fun n h0 hn => by
  show divisor T i n (f - g) = 0; rw [partialDeriv_sub, mem_ker_of_partialDeriv hf h0 hn, mem_ker_of_partialDeriv hg h0 hn, sub_zero]

lemma mem_ker_smul (i : Fin j) (q : ℕ) (c : P) {f : series j P} (hf : Annihilates T i q f) :
    Annihilates T i q (c • f) := fun n h0 hn => by
  show divisor T i n (c • f) = 0; rw [partialDeriv_smul, mem_ker_of_partialDeriv hf h0 hn, smul_zero]

lemma mem_ker_mul (i : Fin j) (q : ℕ) {f g : series j P} (hf : Annihilates T i q f) (hg : Annihilates T i q g) :
    Annihilates T i q (f * g) := fun n h0 hn => by
  show divisor T i n (f * g) = 0
  rw [partialDeriv_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.1 with h | h
  · rw [mem_ker_of_partialDeriv hg (by omega) (by omega), mul_zero]
  · rw [mem_ker_of_partialDeriv hf h (by omega), zero_mul]

lemma mem_ker_algebraMap (i : Fin j) (q : ℕ) (c : P) : Annihilates T i q (algebraMap P (series j P) c) :=
  fun n h0 _ => by show divisor T i n _ = 0; rw [partialDeriv_algebraMap, if_neg (by omega)]

lemma mem_ker_C (i : Fin j) (q : ℕ) (c : P) : Annihilates T i q (C c) :=
  fun n h0 _ => by show divisor T i n _ = 0; rw [partialDeriv_C, if_neg (by omega)]

lemma mem_ker_one (i : Fin j) (q : ℕ) : Annihilates T i q (1 : series j P) := by
  simpa using mem_ker_algebraMap (T := T) i q 1

lemma mem_ker_mono (i : Fin j) {q q' : ℕ} (h : q' ≤ q) {f : series j P} (hf : Annihilates T i q f) : Annihilates T i q' f :=
  fun n h0 hn => hf n h0 (by omega)

lemma partialDeriv_leibniz (hT1 : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (hq : 0 < q) {f g : series j P}
    (hf : Annihilates T i q f) (hg : Annihilates T i q g) :
    divisor T i q (f * g) = divisor T i q f * g + f * divisor T i q g := by
  rw [partialDeriv_mul, Finset.sum_eq_add_of_mem (q, 0) (0, q) (by simp) (by simp)
    (by simp; omega)]
  · rw [partialDeriv_zero_index hT1, partialDeriv_zero_index hT1]
  · intro x hx hne
    rw [mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · exfalso; apply hne.2; ext <;> simp <;> omega
    · rcases Nat.eq_zero_or_pos x.2 with h' | h'
      · exfalso; apply hne.1; ext <;> simp <;> omega
      · rw [mem_ker_of_partialDeriv hf h (by omega), zero_mul]
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
