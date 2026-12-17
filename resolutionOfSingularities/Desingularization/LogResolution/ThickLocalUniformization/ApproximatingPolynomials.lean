import Mathlib

open Finset

namespace Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {ι : Type*} [Fintype ι] {κ : Type*} [CommRing κ]

theorem norm_sub_le_max_norm_sub (a b c : Ω) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_mul_sub_mul_le {a b a' b' : Ω} {A B θ : ℝ} (hθ : 0 ≤ θ) (hA : 1 ≤ A) (hB : 1 ≤ B) (ha : ‖a‖ ≤ A)
    (hb : ‖b'‖ ≤ B) (h1 : ‖a - a'‖ ≤ A * θ) (h2 : ‖b - b'‖ ≤ B * θ) : ‖a * b - a' * b'‖ ≤ A * B * θ := by
  refine (norm_sub_le_max_norm_sub _ (a * b') _).trans (max_le ?_ ?_)
  · rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul ha h2 (norm_nonneg _) (by linarith)
  · rw [← sub_mul, norm_mul, mul_right_comm]
    exact mul_le_mul h1 hb (norm_nonneg _) (by positivity)

theorem norm_pow_sub_pow_le {a a' : Ω} {R θ : ℝ} (hθ : 0 ≤ θ) (hR : 1 ≤ R) (ha : ‖a‖ ≤ R) (ha' : ‖a'‖ ≤ R)
    (h : ‖a - a'‖ ≤ θ) (n : ℕ) : ‖a ^ n - a' ^ n‖ ≤ R ^ n * θ := by
  induction n with
  | zero => simpa using hθ
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    refine norm_mul_sub_mul_le hθ (one_le_pow₀ hR) hR ?_ ha' ih (h.trans (le_mul_of_one_le_left hθ hR))
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha n

theorem norm_prod_pow_le_and_norm_prod_pow_sub_le {y y' : ι → Ω} {R θ : ℝ} (hθ : 0 ≤ θ) (hR : 1 ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) (hy' : ∀ i, ‖y' i‖ ≤ R)
    (h : ∀ i, ‖y i - y' i‖ ≤ θ) (d : ι → ℕ) (S : Finset ι) :
    ‖∏ i ∈ S, y' i ^ d i‖ ≤ R ^ (∑ i ∈ S, d i) ∧
      ‖∏ i ∈ S, y i ^ d i - ∏ i ∈ S, y' i ^ d i‖ ≤ R ^ (∑ i ∈ S, d i) * θ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hθ
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, pow_add]
    have e : ∀ z : Ω, ‖z‖ ≤ R → ‖z ^ d a‖ ≤ R ^ d a := fun z hz => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _
    refine ⟨?_, norm_mul_sub_mul_le hθ (one_le_pow₀ hR) (one_le_pow₀ hR) (e _ (hy a)) ih.1
      (norm_pow_sub_pow_le hθ hR (hy a) (hy' a) (h a) _) ih.2⟩
    rw [norm_mul]
    exact mul_le_mul (e _ (hy' a)) ih.1 (norm_nonneg _) (by positivity)

noncomputable def evalVia (χ : κ → Ω) (y : ι → Ω) (P : MvPolynomial ι κ) : Ω :=
  ∑ d ∈ P.support, χ (P.coeff d) * ∏ i, y i ^ d i

omit [IsUltrametricDist Ω] in
theorem evalVia_eq_eval₂ (χ : κ →+* Ω) (y : ι → Ω) (P : MvPolynomial ι κ) : evalVia χ y P = MvPolynomial.eval₂ χ y P := by
  rw [evalVia, MvPolynomial.eval₂_eq']

theorem exists_norm_evalVia_sub_le_mul (P : MvPolynomial ι κ) {R : ℝ} (hR : 1 ≤ R) : ∃ L : ℝ, 1 ≤ L ∧
    ∀ (χ χ' : κ → Ω) (y y' : ι → Ω) (θ : ℝ), 0 ≤ θ → (∀ c, ‖χ c‖ ≤ 1) → (∀ c, ‖χ c - χ' c‖ ≤ θ) →
      (∀ i, ‖y i‖ ≤ R) → (∀ i, ‖y' i‖ ≤ R) → (∀ i, ‖y i - y' i‖ ≤ θ) → ‖evalVia χ y P - evalVia χ' y' P‖ ≤ L * θ := by
  refine ⟨R ^ (∑ d ∈ P.support, ∑ i, d i), one_le_pow₀ hR, fun χ χ' y y' θ hθ h1 h2 hy hy' h => ?_⟩
  rw [evalVia, evalVia, ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd => ?_
  obtain ⟨m1, m2⟩ := norm_prod_pow_le_and_norm_prod_pow_sub_le hθ hR hy hy' h (fun i => d i) univ
  have := norm_mul_sub_mul_le hθ le_rfl (one_le_pow₀ hR) (h1 (P.coeff d)) m1 (by simpa using h2 (P.coeff d)) m2
  refine this.trans (mul_le_mul_of_nonneg_right ?_ hθ)
  rw [one_mul]
  exact pow_le_pow_right₀ hR (single_le_sum (f := fun d : ι →₀ ℕ => ∑ i, d i) (fun _ _ => Nat.zero_le _) hd)

section
variable (p : ℕ) (s : Finset κ) (σ : κ → ι) (f : κ → κ → κ) (Q : κ → Ω)

noncomputable def approxPoly : ℕ → κ → MvPolynomial ι Ω
  | 0, c => MvPolynomial.C (Q c)
  | n + 1, c => ∑ u ∈ s, approxPoly n (f c u) ^ p * MvPolynomial.X (σ u)

variable {p s σ f Q}

theorem norm_eval_approxPoly_le_one (hQ : ∀ c, ‖Q c‖ ≤ 1) (y : ι → Ω) (hy : ∀ u ∈ s, ‖y (σ u)‖ ≤ 1) (n : ℕ) (c : κ) :
    ‖MvPolynomial.eval y (approxPoly p s σ f Q n c)‖ ≤ 1 := by
  induction n generalizing c with
  | zero => simpa [approxPoly] using hQ c
  | succ n ih =>
    rw [approxPoly, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun u hu => ?_
    rw [map_mul, map_pow, MvPolynomial.eval_X, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (ih _)) (norm_nonneg _) (hy u hu)

theorem norm_eval_approxPoly_sub_eval_le (hQ : ∀ c, ‖Q c‖ ≤ 1) (y y' : ι → Ω) (hy : ∀ u ∈ s, ‖y (σ u)‖ ≤ 1) (hy' : ∀ u ∈ s, ‖y' (σ u)‖ ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ i, ‖y i - y' i‖ ≤ θ) (n : ℕ) (c : κ) :
    ‖MvPolynomial.eval y (approxPoly p s σ f Q n c) - MvPolynomial.eval y' (approxPoly p s σ f Q n c)‖ ≤ θ := by
  induction n generalizing c with
  | zero => simpa [approxPoly] using hθ
  | succ n ih =>
    rw [approxPoly, map_sum, map_sum, ← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hθ fun u hu => ?_
    simp only [map_mul, map_pow, MvPolynomial.eval_X]
    have h1 := norm_pow_sub_pow_le hθ le_rfl (norm_eval_approxPoly_le_one (p := p) (f := f) hQ y hy n (f c u)) (norm_eval_approxPoly_le_one (p := p) (f := f) hQ y' hy' n (f c u))
      (ih (f c u)) p
    have h0 : ‖MvPolynomial.eval y (approxPoly p s σ f Q n (f c u)) ^ p‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_eval_approxPoly_le_one hQ y hy n _)
    simpa using norm_mul_sub_mul_le hθ le_rfl le_rfl h0 (hy' u hu) (by simpa using h1) (by simpa using h (σ u))

theorem norm_sub_eval_approxPoly_le_pow [Fact p.Prime] [CharP Ω p] (hf : ∀ c, c = ∑ u ∈ s, f c u ^ p * u) (χ : κ →+* Ω) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hχ : ∀ c, ‖χ c - Q c‖ ≤ ρ) (y : ι → Ω) (hy : ∀ u ∈ s, y (σ u) = χ u)
    (hy1 : ∀ u ∈ s, ‖y (σ u)‖ ≤ 1) (n : ℕ) (c : κ) :
    ‖χ c - MvPolynomial.eval y (approxPoly p s σ f Q n c)‖ ≤ ρ ^ (n + 1) := by
  induction n generalizing c with
  | zero => simpa [approxPoly] using hχ c
  | succ n ih =>
    have e : χ c = ∑ u ∈ s, χ (f c u) ^ p * y (σ u) := by
      conv_lhs => rw [hf c]
      rw [map_sum]
      exact sum_congr rfl fun u hu => by rw [map_mul, map_pow, hy u hu]
    rw [e, approxPoly, map_sum, ← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun u hu => ?_
    simp only [map_mul, map_pow, MvPolynomial.eval_X]
    rw [← sub_mul, ← sub_pow_char, norm_mul, norm_pow]
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc _ ≤ (ρ ^ (n + 1)) ^ p * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ih _) p) (hy1 u hu) (norm_nonneg _) (by positivity)
      _ = ρ ^ ((n + 1) * p) := by rw [mul_one, pow_mul]
      _ ≤ ρ ^ (n + 1 + 1) := pow_le_pow_of_le_one hρ0 hρ (by nlinarith)
end

end Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox
