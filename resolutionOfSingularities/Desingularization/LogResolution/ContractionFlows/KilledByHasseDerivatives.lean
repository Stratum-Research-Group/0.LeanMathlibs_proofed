import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ContractionFlows.LineTaylorAlgHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset.HasAntidiagonal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma one_add_X_pow_charPow (N : ℕ) :
    (1 + Polynomial.X : Polynomial R) ^ p ^ N = 1 + Polynomial.X ^ p ^ N := by
  rw [add_pow_char_pow, one_pow]

lemma choose_mul_charPow_add_eq_one (N a b : ℕ) (hb : b < p ^ N) : ((a * p ^ N + b).choose b : R) = 1 := by
  have h1 : (1 + Polynomial.X : Polynomial R) ^ (a * p ^ N + b) =
      (1 + Polynomial.X ^ p ^ N) ^ a * (1 + Polynomial.X) ^ b := by
    rw [pow_add, mul_comm a, pow_mul, one_add_X_pow_charPow]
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

lemma choose_succ_mul_charPow_charPow (N k : ℕ) : (((k + 1) * p ^ N).choose (p ^ N) : R) = k + 1 := by
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have h1 : (1 + Polynomial.X : Polynomial R) ^ ((k + 1) * p ^ N) =
      Polynomial.expand R (p ^ N) ((1 + Polynomial.X) ^ (k + 1)) := by
    rw [mul_comm, pow_mul, one_add_X_pow_charPow]; simp
  have := congrArg (fun F => Polynomial.coeff F (p ^ N)) h1
  simp only [Polynomial.coeff_one_add_X_pow] at this
  rw [this]
  have h3 := Polynomial.coeff_expand_mul (R := R) hq ((1 + Polynomial.X) ^ (k + 1)) 1
  rw [one_mul] at h3
  rw [h3, Polynomial.coeff_one_add_X_pow]
  simp
end

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
  {p : ℕ} [Fact p.Prime] [CharP P p]

lemma hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives {i : Fin j} {q : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) {n : ℕ} (h0 : 0 < n) (hn : n < q) :
    hasseDerivAlong T i n f = 0 := hf n h0 hn

section
variable {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (huniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T) [Infinite P]
include hT huniq

lemma iterate_hasseDerivAlong_charPow_eq_factorial_smul (i : Fin j) (N k : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    (hasseDerivAlong T i (p ^ N))^[k] f = (k.factorial : P) • hasseDerivAlong T i (k * p ^ N) f := by
  induction k with
  | zero => simp [hasseDerivAlong_order_zero_eq_self hT.1]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hasseDerivAlong_smul, hasseDerivAlong_hasseDerivAlong hT huniq, smul_smul,
      show p ^ N + k * p ^ N = (k + 1) * p ^ N by ring, choose_succ_mul_charPow_charPow, Nat.factorial_succ]
    congr 1; push_cast; ring

lemma iterate_char_hasseDerivAlong_charPow_eq_zero (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : (hasseDerivAlong T i (p ^ N))^[p] f = 0 := by
  rw [iterate_hasseDerivAlong_charPow_eq_factorial_smul hT huniq, (CharP.cast_eq_zero_iff P p _).2
    (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl), zero_smul]

lemma isKilledByHasseDerivatives_hasseDerivAlong (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsKilledByHasseDerivatives T i (p ^ N) f) :
    IsKilledByHasseDerivatives T i (p ^ N) (hasseDerivAlong T i (p ^ N) f) := by
  intro n hn0 hn
  show hasseDerivAlong T i n _ = 0
  have h1 := hasseDerivAlong_hasseDerivAlong hT huniq i (p ^ N) n f
  rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf hn0 hn, hasseDerivAlong_zero, add_comm] at h1
  have h2 := hasseDerivAlong_hasseDerivAlong hT huniq i n (p ^ N) f
  have hc : ((n + p ^ N).choose n : P) = 1 := by
    have := choose_mul_charPow_add_eq_one (R := P) N 1 n hn; rwa [one_mul, add_comm] at this
  have hc' : ((n + p ^ N).choose (p ^ N) : P) = 1 := by
    rw [← Nat.choose_symm_add]; exact hc
  show hasseDerivAlong T i n (hasseDerivAlong T i (p ^ N) f) = 0
  rw [h2, hc, one_smul]
  rw [hc', one_smul] at h1
  exact h1.symm

lemma isKilledByHasseDerivatives_succ_of_hasseDeriv_eq_zero (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsKilledByHasseDerivatives T i (p ^ N) f) (h0 : hasseDerivAlong T i (p ^ N) f = 0) :
    IsKilledByHasseDerivatives T i (p ^ (N + 1)) f := by
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  intro n hn0 hn
  show hasseDerivAlong T i n _ = 0
  have hn' : n = n / p ^ N * p ^ N + n % p ^ N := by rw [Nat.div_add_mod']
  have ha : n / p ^ N < p := by
    rw [Nat.div_lt_iff_lt_mul hq]; rw [pow_succ] at hn; linarith
  have hb : n % p ^ N < p ^ N := Nat.mod_lt _ hq
  by_cases hb0 : n % p ^ N = 0
  · have ha0 : 0 < n / p ^ N := by
      rcases Nat.eq_zero_or_pos (n / p ^ N) with h | h
      · rw [h, hb0] at hn'; omega
      · exact h
    have h1 := iterate_hasseDerivAlong_charPow_eq_factorial_smul hT huniq i N (n / p ^ N) f
    obtain ⟨c, hc⟩ : ∃ c, n / p ^ N = c + 1 := ⟨n / p ^ N - 1, by omega⟩
    rw [hc, Function.iterate_succ_apply, h0, Function.iterate_fixed (hasseDerivAlong_zero i _) c, ← hc] at h1
    have hfac : ((n / p ^ N).factorial : P) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff P p, hp.dvd_factorial]; omega
    have := (smul_eq_zero.1 h1.symm).resolve_left hfac
    rw [hn']; rw [hb0, add_zero]; exact this
  · have h1 := hasseDerivAlong_hasseDerivAlong hT huniq i (n / p ^ N * p ^ N) (n % p ^ N) f
    rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf (Nat.pos_of_ne_zero hb0) hb, hasseDerivAlong_zero, Nat.choose_symm_add, ← hn'] at h1
    have hc := choose_mul_charPow_add_eq_one (R := P) N (n / p ^ N) (n % p ^ N) hb
    rw [← hn'] at hc
    rw [hc, one_smul] at h1
    exact h1.symm

lemma isKilledByHasseDerivatives_and_hasseDerivAlong_eq_zero (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsKilledByHasseDerivatives T i (p ^ (N + 1)) f) :
    IsKilledByHasseDerivatives T i (p ^ N) f ∧ hasseDerivAlong T i (p ^ N) f = 0 := by
  have hp := (Fact.out : p.Prime)
  have hlt : p ^ N < p ^ (N + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact ⟨fun n h0 hn => hf n h0 (by omega), hf _ (pow_pos hp.pos N) hlt⟩
end

lemma isKilledByHasseDerivatives_pow_charPow (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IsKilledByHasseDerivatives T i (p ^ N) (f ^ p ^ N) := by
  intro n hn0 hn
  show hasseDerivAlong T i n _ = 0
  exact hasseDerivAlong_pow_char_pow_of_not_dvd i N n f (fun h => by
    have := Nat.le_of_dvd hn0 h; omega)

lemma isKilledByHasseDerivatives_pow_char (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsKilledByHasseDerivatives T i (p ^ N) f) :
    IsKilledByHasseDerivatives T i (p ^ (N + 1)) (f ^ p) := by
  have hp := (Fact.out : p.Prime)
  intro n hn0 hn
  show hasseDerivAlong T i n _ = 0
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have h := hasseDerivAlong_pow_char_pow_mul (T := T) i 1 m f
    rw [pow_one] at h
    rw [h, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf (by rcases Nat.eq_zero_or_pos m with h | h <;> simp_all)
      (by rw [pow_succ] at hn; nlinarith [hp.pos]), zero_pow hp.ne_zero]
  · have h := hasseDerivAlong_pow_char_pow_of_not_dvd (T := T) i 1 n f (by rwa [pow_one])
    rwa [pow_one] at h

lemma isKilledByHasseDerivatives_add (i : Fin j) (q : ℕ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) (hg : IsKilledByHasseDerivatives T i q g) :
    IsKilledByHasseDerivatives T i q (f + g) := fun n h0 hn => by
  show hasseDerivAlong T i n (f + g) = 0; rw [hasseDerivAlong_add, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h0 hn, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hg h0 hn, add_zero]

lemma isKilledByHasseDerivatives_sub (i : Fin j) (q : ℕ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) (hg : IsKilledByHasseDerivatives T i q g) :
    IsKilledByHasseDerivatives T i q (f - g) := fun n h0 hn => by
  show hasseDerivAlong T i n (f - g) = 0; rw [hasseDerivAlong_sub, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h0 hn, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hg h0 hn, sub_zero]

lemma isKilledByHasseDerivatives_smul (i : Fin j) (q : ℕ) (c : P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) :
    IsKilledByHasseDerivatives T i q (c • f) := fun n h0 hn => by
  show hasseDerivAlong T i n (c • f) = 0; rw [hasseDerivAlong_smul, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h0 hn, smul_zero]

lemma isKilledByHasseDerivatives_mul (i : Fin j) (q : ℕ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) (hg : IsKilledByHasseDerivatives T i q g) :
    IsKilledByHasseDerivatives T i q (f * g) := fun n h0 hn => by
  show hasseDerivAlong T i n (f * g) = 0
  rw [hasseDerivAlong_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.1 with h | h
  · rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hg (by omega) (by omega), mul_zero]
  · rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h (by omega), zero_mul]

lemma isKilledByHasseDerivatives_algebraMap (i : Fin j) (q : ℕ) (c : P) : IsKilledByHasseDerivatives T i q (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) :=
  fun n h0 _ => by show hasseDerivAlong T i n _ = 0; rw [hasseDerivAlong_algebraMap, if_neg (by omega)]

lemma isKilledByHasseDerivatives_C (i : Fin j) (q : ℕ) (c : P) : IsKilledByHasseDerivatives T i q (C c) :=
  fun n h0 _ => by show hasseDerivAlong T i n _ = 0; rw [hasseDerivAlong_C, if_neg (by omega)]

lemma isKilledByHasseDerivatives_one (i : Fin j) (q : ℕ) : IsKilledByHasseDerivatives T i q (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  simpa using isKilledByHasseDerivatives_algebraMap (T := T) i q 1

lemma isKilledByHasseDerivatives_of_le (i : Fin j) {q q' : ℕ} (h : q' ≤ q) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) : IsKilledByHasseDerivatives T i q' f :=
  fun n h0 hn => hf n h0 (by omega)

lemma hasseDerivAlong_mul_of_isKilledByHasseDerivatives (hT1 : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (hq : 0 < q) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : IsKilledByHasseDerivatives T i q f) (hg : IsKilledByHasseDerivatives T i q g) :
    hasseDerivAlong T i q (f * g) = hasseDerivAlong T i q f * g + f * hasseDerivAlong T i q g := by
  rw [hasseDerivAlong_mul, Finset.sum_eq_add_of_mem (q, 0) (0, q) (by simp) (by simp)
    (by simp; omega)]
  · rw [hasseDerivAlong_order_zero_eq_self hT1, hasseDerivAlong_order_zero_eq_self hT1]
  · intro x hx hne
    rw [mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · exfalso; apply hne.2; ext <;> simp <;> omega
    · rcases Nat.eq_zero_or_pos x.2 with h' | h'
      · exfalso; apply hne.1; ext <;> simp <;> omega
      · rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h (by omega), zero_mul]
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong
