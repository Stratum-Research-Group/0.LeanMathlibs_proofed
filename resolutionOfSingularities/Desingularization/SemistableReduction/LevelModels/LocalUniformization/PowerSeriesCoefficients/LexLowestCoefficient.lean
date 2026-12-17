import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {K : Type u} [Field K] {σ : Type}

theorem hasCoeffsIn_add {O : Subring K} {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (O : Set K) P)
    (hQ : HasCoeffsIn (O : Set K) Q) : HasCoeffsIn (O : Set K) (P + Q) := fun d => by
  rw [map_add]; exact O.add_mem (hP d) (hQ d)

theorem hasCoeffsIn_mul {O : Subring K} {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (O : Set K) P)
    (hQ : HasCoeffsIn (O : Set K) Q) : HasCoeffsIn (O : Set K) (P * Q) := fun d => by
  classical
  rw [coeff_mul]; exact O.sum_mem fun p _ => O.mul_mem (hP _) (hQ _)

def seriesSubring (O : Subring K) : Subring (MvPowerSeries σ K) where
  carrier := {P | HasCoeffsIn (O : Set K) P}
  mul_mem' := fun {_ _} ha hb => hasCoeffsIn_mul ha hb
  one_mem' := fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  add_mem' := fun {_ _} ha hb => hasCoeffsIn_add ha hb
  zero_mem' := fun d => by simp [O.zero_mem]
  neg_mem' := fun {P} hP d => by
    simp only [map_neg]; exact O.neg_mem (hP d)

theorem mem_seriesSubring {O : Subring K} {P : MvPowerSeries σ K} : P ∈ (seriesSubring O : Subring (MvPowerSeries σ K)) ↔
    HasCoeffsIn (O : Set K) P := Iff.rfl

theorem exists_coeff_ne_zero {P : MvPowerSeries σ K} (h : P ≠ 0) : ∃ d, coeff d P ≠ 0 := by
  by_contra h'
  push Not at h'
  exact h (MvPowerSeries.ext fun d => by simpa using h' d)

section
variable [LinearOrder σ]

theorem not_toLex_lt_zero (c : σ →₀ ℕ) : ¬ toLex c < toLex (0 : σ →₀ ℕ) := by
  intro h
  obtain ⟨i, -, hi⟩ := Finsupp.Lex.lt_iff.1 h
  exact Nat.not_lt_zero _ hi

theorem toLex_lt_or_toLex_lt_of_add_le {a b i j : σ →₀ ℕ} (hle : toLex (i + j) ≤ toLex (a + b)) (hne : (i, j) ≠ (a, b)) :
    toLex i < toLex a ∨ toLex j < toLex b := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rcases h1.lt_or_eq with h1 | h1
  · have : toLex a + toLex b < toLex i + toLex j := add_lt_add_of_lt_of_le h1 h2
    exact absurd hle (not_le.2 (by simpa [toLex_add] using this))
  rcases h2.lt_or_eq with h2 | h2
  · have : toLex a + toLex b < toLex i + toLex j := add_lt_add_of_le_of_lt h1.le h2
    exact absurd hle (not_le.2 (by simpa [toLex_add] using this))
  exact hne (by rw [toLex_inj.1 h1.symm, toLex_inj.1 h2.symm])

theorem coeff_mul_of_lex_lowest (O : Subring K) (M : AddSubmonoid K) (hM : ∀ x ∈ O, ∀ y ∈ M, x * y ∈ M)
    {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (O : Set K) P) (hQ : HasCoeffsIn (O : Set K) Q) (a b : σ →₀ ℕ)
    (ha : ∀ a', toLex a' < toLex a → coeff a' P ∈ M) (hb : ∀ b', toLex b' < toLex b → coeff b' Q ∈ M) :
    (∀ c, toLex c < toLex (a + b) → coeff c (P * Q) ∈ M) ∧
      ∃ m ∈ M, coeff (a + b) (P * Q) = coeff a P * coeff b Q + m := by
  classical
  have term : ∀ c, toLex c ≤ toLex (a + b) → ∀ p ∈ Finset.HasAntidiagonal.antidiagonal c, p ≠ (a, b) →
      coeff p.1 P * coeff p.2 Q ∈ M := by
    intro c hc p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases toLex_lt_or_toLex_lt_of_add_le (i := p.1) (j := p.2) (by rw [hp]; exact hc) hne with h | h
    · rw [mul_comm]; exact hM _ (hQ _) _ (ha _ h)
    · exact hM _ (hP _) _ (hb _ h)
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [coeff_mul]
    refine sum_mem fun p hp => term c hc.le p hp ?_
    rintro rfl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact (lt_irrefl _) (hp ▸ hc)
  · have hmem : (a, b) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    refine ⟨∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b), coeff p.1 P * coeff p.2 Q,
      sum_mem fun p hp => term _ le_rfl p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp), ?_⟩
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]

theorem coeff_pow_of_lex_lowest (O : Subring K) (M : AddSubmonoid K) (hM : ∀ x ∈ O, ∀ y ∈ M, x * y ∈ M)
    {Q : MvPowerSeries σ K} (hQ : HasCoeffsIn (O : Set K) Q) (e : σ →₀ ℕ)
    (he : ∀ e', toLex e' < toLex e → coeff e' Q ∈ M) (n : ℕ) :
    (∀ c, toLex c < toLex (n • e) → coeff c (Q ^ n) ∈ M) ∧
      ∃ m ∈ M, coeff (n • e) (Q ^ n) = coeff e Q ^ n + m := by
  induction n with
  | zero =>
    refine ⟨fun c hc => absurd (by simpa using hc) (not_toLex_lt_zero c), 0, M.zero_mem, ?_⟩
    classical
    simp
  | succ n ih =>
    have hQn : HasCoeffsIn (O : Set K) (Q ^ n) :=
      (mem_seriesSubring (O := O)).1 (pow_mem ((mem_seriesSubring (O := O)).2 hQ) n)
    obtain ⟨h1, h2⟩ := coeff_mul_of_lex_lowest O M hM hQn hQ (n • e) e ih.1 he
    obtain ⟨m, hm, hmeq⟩ := ih.2
    obtain ⟨m', hm', hm'eq⟩ := h2
    refine ⟨fun c hc => ?_, m * coeff e Q + m', ?_, ?_⟩
    · rw [pow_succ]; exact h1 c (by rwa [succ_nsmul] at hc)
    · exact add_mem (by rw [mul_comm]; exact hM _ (hQ _) _ hm) hm'
    · rw [pow_succ, succ_nsmul, hm'eq, hmeq]; ring

end
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
