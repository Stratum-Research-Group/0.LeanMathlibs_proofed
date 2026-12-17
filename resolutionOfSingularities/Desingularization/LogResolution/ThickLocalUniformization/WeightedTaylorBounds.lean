import Desingularization.LogResolution.ThickLocalUniformization.UnitBallSubring
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.DualDerivations
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

section
variable {R F : Type u} [CommRing R] [NormedField F] [IsUltrametricDist F] {ι : Type} [Fintype ι]

noncomputable def linearTerm (t : ι → R) (d : ι → Derivation ℤ R R) (P σ σ' : R →+* F) (f : R) : F :=
  ∑ i, P (d i f) * (σ (t i) - σ' (t i))

omit [IsUltrametricDist F] in
theorem linearTerm_mul (t : ι → R) (d : ι → Derivation ℤ R R) (P σ σ' : R →+* F) (x y : R) :
    linearTerm t d P σ σ' (x * y) = P x * linearTerm t d P σ σ' y + P y * linearTerm t d P σ σ' x := by
  simp only [linearTerm, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [IsUltrametricDist F] in
theorem linearTerm_add (t : ι → R) (d : ι → Derivation ℤ R R) (P σ σ' : R →+* F) (x y : R) :
    linearTerm t d P σ σ' (x + y) = linearTerm t d P σ σ' x + linearTerm t d P σ σ' y := by
  simp only [linearTerm, map_add, add_mul, Finset.sum_add_distrib]

omit [IsUltrametricDist F] in
theorem linearTerm_coordinate [DecidableEq ι] {t : ι → R} {d : ι → Derivation ℤ R R} (hd : IsDualDerivations t d) (P σ σ' : R →+* F) (j : ι) :
    linearTerm t d P σ σ' (t j) = σ (t j) - σ' (t j) := by
  unfold linearTerm
  rw [Finset.sum_eq_single j]
  · rw [hd j j]; simp
  · intro i _ hi; rw [hd i j]; simp [hi]
  · simp

structure WeightedTaylorBounds (t : ι → R) (d : ι → Derivation ℤ R R) (P σ σ' : R →+* F) (δ ε c : ℝ) (f : R) : Prop where
  hP : ‖P f‖ ≤ c
  h1 : ‖σ f - P f‖ ≤ δ * c
  h2 : ‖σ' f - P f‖ ≤ δ * c
  hl : ‖linearTerm t d P σ σ' f‖ ≤ ε * c
  hx : ‖σ f - σ' f - linearTerm t d P σ σ' f‖ ≤ δ * ε * c

theorem WeightedTaylorBounds.mul {t : ι → R} {d : ι → Derivation ℤ R R} {P σ σ' : R →+* F} {δ ε a b : ℝ} (hδ : δ ≤ 1) {x y : R}
    (hx : WeightedTaylorBounds t d P σ σ' δ ε a x) (hy : WeightedTaylorBounds t d P σ σ' δ ε b y) : WeightedTaylorBounds t d P σ σ' δ ε (a * b) (x * y) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hx.hP
  have hb : 0 ≤ b := (norm_nonneg _).trans hy.hP
  have n1 : ‖σ x‖ ≤ a := by
    have : σ x = (σ x - P x) + P x := by ring
    rw [this]; exact norm_add_le_of_le (hx.h1.trans (by nlinarith)) hx.hP
  have n1' : ‖σ' x‖ ≤ a := by
    have : σ' x = (σ' x - P x) + P x := by ring
    rw [this]; exact norm_add_le_of_le (hx.h2.trans (by nlinarith)) hx.hP
  have n2 : ‖σ' y‖ ≤ b := by
    have : σ' y = (σ' y - P y) + P y := by ring
    rw [this]; exact norm_add_le_of_le (hy.h2.trans (by nlinarith)) hy.hP
  refine ⟨by rw [map_mul]; exact norm_mul_le_of_le hx.hP hy.hP, ?_, ?_, ?_, ?_⟩
  · have : σ (x * y) - P (x * y) = σ x * (σ y - P y) + (σ x - P x) * P y := by simp only [map_mul]; ring
    rw [this]
    exact norm_add_le_of_le ((norm_mul_le_of_le n1 hy.h1).trans (le_of_eq (by ring))) ((norm_mul_le_of_le hx.h1 hy.hP).trans (le_of_eq (by ring)))
  · have : σ' (x * y) - P (x * y) = σ' x * (σ' y - P y) + (σ' x - P x) * P y := by simp only [map_mul]; ring
    rw [this]
    exact norm_add_le_of_le ((norm_mul_le_of_le n1' hy.h2).trans (le_of_eq (by ring))) ((norm_mul_le_of_le hx.h2 hy.hP).trans (le_of_eq (by ring)))
  · rw [linearTerm_mul]
    exact norm_add_le_of_le ((norm_mul_le_of_le hx.hP hy.hl).trans (le_of_eq (by ring))) ((norm_mul_le_of_le hy.hP hx.hl).trans (le_of_eq (by ring)))
  · have : σ (x * y) - σ' (x * y) - linearTerm t d P σ σ' (x * y) =
        (σ x * (σ y - σ' y - linearTerm t d P σ σ' y) + (σ x - P x) * linearTerm t d P σ σ' y) +
        (σ' y * (σ x - σ' x - linearTerm t d P σ σ' x) + (σ' y - P y) * linearTerm t d P σ σ' x) := by
      rw [linearTerm_mul]; simp only [map_mul]; ring
    rw [this]
    exact norm_add_le_of_le (norm_add_le_of_le ((norm_mul_le_of_le n1 hy.hx).trans (le_of_eq (by ring))) ((norm_mul_le_of_le hx.h1 hy.hl).trans (le_of_eq (by ring))))
      (norm_add_le_of_le ((norm_mul_le_of_le n2 hx.hx).trans (le_of_eq (by ring))) ((norm_mul_le_of_le hy.h2 hx.hl).trans (le_of_eq (by ring))))

variable {p : ℕ} [Fact p.Prime] [CharP R p] [CharP F p] [DecidableEq ι]

theorem weightedTaylorBounds_one {t : ι → R} {d : ι → Derivation ℤ R R} (ht : SpansByPMonomials p t) (hd : IsDualDerivations t d) {P σ σ' : R →+* F}
    (hP : ∀ f, ‖P f‖ ≤ 1) {δ ε : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (hδ : δ ≤ 1) (h1 : ∀ f, ‖σ f - P f‖ ≤ δ)
    (h2 : ∀ f, ‖σ' f - P f‖ ≤ δ) (h3 : ∀ f, ‖σ f - σ' f‖ ≤ ε) (f : R) : WeightedTaylorBounds t d P σ σ' δ ε 1 f := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hδε : 0 ≤ δ * ε := mul_nonneg (hε.trans hεδ) hε
  have mk : ∀ f, ‖σ f - σ' f - linearTerm t d P σ σ' f‖ ≤ δ * ε → WeightedTaylorBounds t d P σ σ' δ ε 1 f := fun f h =>
    ⟨hP f, by simpa using h1 f, by simpa using h2 f, by
      rw [mul_one]; exact norm_sum_le_of_le _ _ hε fun i _ => (norm_mul_le_of_le (hP _) (h3 _)).trans (one_mul _).le, by simpa using h⟩
  refine induction_of_spansByPMonomials ht (WeightedTaylorBounds t d P σ σ' δ ε 1) (mk _ ?_) (mk _ ?_) (fun x y hx hy => mk _ ?_)
    (fun x y hx hy => by simpa using hx.mul hδ hy) (fun i => mk _ ?_) (fun a => mk _ ?_) f
  · simpa [linearTerm] using hδε
  · simpa [linearTerm] using hδε
  · have : σ (x + y) - σ' (x + y) - linearTerm t d P σ σ' (x + y) =
        (σ x - σ' x - linearTerm t d P σ σ' x) + (σ y - σ' y - linearTerm t d P σ σ' y) := by
      rw [linearTerm_add]; simp only [map_add]; ring
    rw [this]; exact norm_add_le_of_le (by simpa using hx.hx) (by simpa using hy.hx)
  · rw [linearTerm_coordinate hd]; simpa using hδε
  · have h0 : linearTerm t d P σ σ' (a ^ p) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero, zero_mul]
    rw [h0, sub_zero, map_pow, map_pow, ← sub_pow_char, norm_pow]
    have hz0 : 0 ≤ ‖σ a - σ' a‖ := norm_nonneg _
    refine (pow_le_pow_of_le_one hz0 ((h3 a).trans (hεδ.trans hδ)) hp2).trans ?_
    rw [sq]; exact mul_le_mul ((h3 a).trans hεδ) (h3 a) hz0 (hε.trans hεδ)

theorem weightedTaylorBounds_of_mem_logMonomialSubmonoid {t ν : ι → R} {d : ι → Derivation ℤ R R} (ht : SpansByPMonomials p t) (hd : IsDualDerivations t d) {P σ σ' : R →+* F}
    (hP : ∀ f, ‖P f‖ ≤ 1) {δ ε : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (hδ : δ ≤ 1) (h1 : ∀ f, ‖σ f - P f‖ ≤ δ)
    (h2 : ∀ f, ‖σ' f - P f‖ ≤ δ) (h3 : ∀ f, ‖σ f - σ' f‖ ≤ ε)
    (c1 : ∀ j, ‖σ (t j) - P (t j)‖ ≤ δ * ‖P (ν j)‖) (c2 : ∀ j, ‖σ' (t j) - P (t j)‖ ≤ δ * ‖P (ν j)‖)
    (c3 : ∀ j, ‖σ (t j) - σ' (t j)‖ ≤ ε * ‖P (ν j)‖) {f : R} (hf : f ∈ logMonomialSubmonoid t ν) :
    WeightedTaylorBounds t d P σ σ' δ ε ‖P f‖ f := by
  induction hf using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hu | ⟨j, hj, rfl⟩
    · obtain ⟨u, rfl⟩ := hu
      have : ‖P u‖ = 1 := by
        have h : ‖P u‖ * ‖P (↑u⁻¹ : R)‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
        have := hP u; have := hP (↑u⁻¹ : R); have := norm_nonneg (P u); have := norm_nonneg (P (↑u⁻¹ : R))
        nlinarith
      rw [this]; exact weightedTaylorBounds_one ht hd hP hε hεδ hδ h1 h2 h3 _
    · refine ⟨le_rfl, hj ▸ c1 j, hj ▸ c2 j, by rw [linearTerm_coordinate hd]; exact hj ▸ c3 j, ?_⟩
      rw [linearTerm_coordinate hd, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (hε.trans hεδ) hε) (norm_nonneg _)
  | one => simpa using weightedTaylorBounds_one ht hd hP hε hεδ hδ h1 h2 h3 1
  | mul x y _ _ hx hy => rw [map_mul, norm_mul]; exact hx.mul hδ hy
end

end Desingularization.LogResolution.ThickLocalUniformization.DualDerivations
