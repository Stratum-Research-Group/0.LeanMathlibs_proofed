import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.SemistableReduction.TaylorPolydiscs.TangentFiberIntegralInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition

section
variable {σ : Type} {R : Type*} [CommRing R]

def boxVanishingIdeal (σ : Type) (R : Type*) [CommRing R] (q : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {a | ∀ K : σ →₀ ℕ, (∀ i, K i < q) → coeff K a = 0}
  add_mem' {a b} ha hb K hK := by simp [ha K hK, hb K hK]
  zero_mem' K _ := by simp
  smul_mem' c a ha K hK := by
    classical
    show coeff K (c * a) = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hle : x.2 ≤ K := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; rw [← hx]; exact le_add_self
    rw [ha x.2 fun i => lt_of_le_of_lt (hle i) (hK i), mul_zero]

lemma mem_boxVanishingIdeal_iff {q : ℕ} {a : MvPowerSeries σ R} :
    a ∈ boxVanishingIdeal σ R q ↔ ∀ K : σ →₀ ℕ, (∀ i, K i < q) → coeff K a = 0 := Iff.rfl

lemma charP_mvPowerSeries (p : ℕ) [CharP R p] : CharP (MvPowerSeries σ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries σ R))
    (fun a b h => by simpa using congrArg constantCoeff h) p

lemma pow_mem_boxVanishingIdeal_of_constantCoeff_eq_zero {p : ℕ} [Fact p.Prime] [CharP R p] (N : ℕ) {x : MvPowerSeries σ R}
    (hx : constantCoeff x = 0) : x ^ p ^ N ∈ boxVanishingIdeal σ R (p ^ N) := by
  classical
  have : ExpChar R p := ExpChar.prime (Fact.out)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro K hK
  rw [← map_iterateFrobenius_expand p hp x N, coeff_map]
  by_cases h0 : K = 0
  · subst h0
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, hx, map_zero]
  · obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := by
      by_contra h; push Not at h; exact h0 (Finsupp.ext h)
    rw [coeff_expand_of_not_dvd (p ^ N) (pow_ne_zero N hp) x (i := i), map_zero]
    exact fun hd => hi (Nat.eq_zero_of_dvd_of_lt hd (hK i))

lemma pow_sub_C_constantCoeff_pow_mem_boxVanishingIdeal {p : ℕ} [Fact p.Prime] [CharP R p] (N : ℕ) (a : MvPowerSeries σ R) :
    a ^ p ^ N - C (constantCoeff a ^ p ^ N) ∈ boxVanishingIdeal σ R (p ^ N) := by
  haveI := charP_mvPowerSeries (σ := σ) (R := R) p
  have e : a ^ p ^ N - C (constantCoeff a ^ p ^ N) = (a - C (constantCoeff a)) ^ p ^ N := by
    rw [sub_pow_char_pow, map_pow]
  rw [e]
  exact pow_mem_boxVanishingIdeal_of_constantCoeff_eq_zero N (by simp)

def degreeVanishingIdeal (σ : Type) (R : Type*) [CommRing R] (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {a | ∀ K : σ →₀ ℕ, K.degree < n → coeff K a = 0}
  add_mem' {a b} ha hb K hK := by simp [ha K hK, hb K hK]
  zero_mem' K _ := by simp
  smul_mem' c a ha K hK := by
    classical
    show coeff K (c * a) = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hle : x.2 ≤ K := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; rw [← hx]; exact le_add_self
    have : x.2.degree ≤ K.degree := Finsupp.degree_mono hle
    rw [ha x.2 (lt_of_le_of_lt this hK), mul_zero]

lemma degreeVanishingIdeal_mul_le (m n : ℕ) : degreeVanishingIdeal σ R m * degreeVanishingIdeal σ R n ≤ degreeVanishingIdeal σ R (m + n) := by
  classical
  rw [Ideal.mul_le]
  intro a ha b hb K hK
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < m
  · rw [ha x.1 h1, zero_mul]
  · rw [hb x.2 (by omega), mul_zero]

lemma degreeVanishingIdeal_one_pow_le (n : ℕ) : degreeVanishingIdeal σ R 1 ^ n ≤ degreeVanishingIdeal σ R n := by
  induction n with
  | zero => intro a _ K hK; exact absurd hK (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    exact le_trans (Ideal.mul_mono_left ih) (by simpa using degreeVanishingIdeal_mul_le (σ := σ) (R := R) n 1)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {O : Type*} [CommRing O] {A : Type*} [CommRing A]

lemma eval₂_add_sub_eval₂_mem_span_and_sub_pderiv_mem_sq (φ : O →+* A) (F : MvPolynomial σ O) (y d : σ → A) :
    MvPolynomial.eval₂ φ (y + d) F - MvPolynomial.eval₂ φ y F ∈ Ideal.span (Set.range d) ∧
    MvPolynomial.eval₂ φ (y + d) F - MvPolynomial.eval₂ φ y F -
      ∑ i, d i * MvPolynomial.eval₂ φ y (MvPolynomial.pderiv i F) ∈
      Ideal.span (Set.range d) ^ 2 := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    constructor
    · have := Ideal.add_mem _ hF.1 hG.1
      convert this using 1; simp only [MvPolynomial.eval₂_add]; ring
    · have := Ideal.add_mem _ hF.2 hG.2
      convert this using 1
      simp only [MvPolynomial.eval₂_add, map_add, mul_add, Finset.sum_add_distrib]; ring
  | mul_X F n hF =>
    set 𝔡 := Ideal.span (Set.range d)
    have hdn : d n ∈ 𝔡 := Ideal.subset_span ⟨n, rfl⟩
    have hs : ∑ i, d i * MvPolynomial.eval₂ φ y (MvPolynomial.pderiv i (F * MvPolynomial.X n)) =
        y n * ∑ i, d i * MvPolynomial.eval₂ φ y (MvPolynomial.pderiv i F) +
          d n * MvPolynomial.eval₂ φ y F := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.single_apply, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
    constructor
    · have := Ideal.add_mem _ (Ideal.mul_mem_right (y n) _ hF.1)
        (Ideal.mul_mem_left _ (MvPolynomial.eval₂ φ (y + d) F) hdn)
      convert this using 1
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.add_apply]; ring
    · have h2 : (MvPolynomial.eval₂ φ (y + d) F - MvPolynomial.eval₂ φ y F) * d n ∈ 𝔡 ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul hF.1 hdn
      have := Ideal.add_mem _ (Ideal.mul_mem_left _ (y n) hF.2) h2
      convert this using 1
      rw [hs]; simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.add_apply]; ring

end

end Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition
