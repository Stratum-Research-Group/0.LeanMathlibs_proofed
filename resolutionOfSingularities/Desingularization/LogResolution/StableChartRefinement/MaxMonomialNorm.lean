import Desingularization.LogResolution.StableChartRefinement.StableRefinements
open scoped NNReal
open MvPolynomial
namespace Desingularization.LogResolution.PushedBall.MonomialNorm

theorem eval₂_smul_of_isHomogeneous {σ : Type*} [Fintype σ] {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (z : σ → S) (τ : S) {n : ℕ} {φ : MvPolynomial σ R} (hφ : φ.IsHomogeneous n) :
    eval₂ f (fun j => τ * z j) φ = τ ^ n * eval₂ f z φ := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    rw [← this, Finsupp.weight_apply]
    simp [Finsupp.sum_fintype]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem valuation_eq_one_of_isUnit {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) (a : w.valuationSubring)
    (ha : IsUnit a) : w (a : Ω) = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : w (a : Ω) * w (b : Ω) = 1 := by
    rw [← map_mul]
    have : ((a * b : w.valuationSubring) : Ω) = 1 := by rw [hb]; rfl
    have e : (a : Ω) * (b : Ω) = 1 := this
    rw [e, map_one]
  have ha1 : w (a : Ω) ≤ 1 := (w.mem_valuationSubring_iff _).1 a.2
  have hb1 : w (b : Ω) ≤ 1 := (w.mem_valuationSubring_iff _).1 b.2
  refine le_antisymm ha1 ?_
  by_contra hlt
  push Not at hlt
  have : w (a : Ω) * w (b : Ω) < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb1) hlt
  exact this.ne h1

def monomial {M : Type*} [CommMonoid M] {r : ℕ} (x : Fin r → M) (α : Fin r → ℕ) : M := ∏ i, x i ^ α i

theorem monomial_add_single {M : Type*} [CommMonoid M] {r : ℕ} (x : Fin r → M) (α : Fin r → ℕ) (i : Fin r) :
    monomial x (α + Pi.single i 1) = monomial x α * x i := by
  classical
  unfold monomial
  simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) {R : Subalgebra k Ω}

theorem coe_monomial {r : ℕ} (x : Fin r → R) (α : Fin r → ℕ) :
    ((monomial x α : R) : Ω) = monomial (fun i => (x i : Ω)) α := by
  unfold monomial; push_cast; rfl

def monomialListSum {r : ℕ} (L : List ((Fin r → ℕ) × R)) (x : Fin r → R) : R := (L.map fun p => p.2 * monomial x p.1).sum

noncomputable def maxMonomialNorm {r : ℕ} (L : List ((Fin r → ℕ) × R)) (x : Fin r → R) : ℝ≥0 :=
  (L.map fun p => w ((monomial x p.1 : R) : Ω)).foldr max 0

theorem le_maxMonomialNorm_of_mem {r : ℕ} (x : Fin r → R) : ∀ (L : List ((Fin r → ℕ) × R)) p, p ∈ L →
    w ((monomial x p.1 : R) : Ω) ≤ maxMonomialNorm w L x
  | [], _, h => by simp at h
  | q :: L, p, h => by
    simp only [maxMonomialNorm, List.map_cons, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_maxMonomialNorm_of_mem x L p h).trans (le_max_right _ _)

theorem maxMonomialNorm_lt {r : ℕ} (x : Fin r → R) {t : ℝ≥0} (ht : 0 < t) : ∀ (L : List ((Fin r → ℕ) × R)),
    (∀ p ∈ L, w ((monomial x p.1 : R) : Ω) < t) → maxMonomialNorm w L x < t
  | [], _ => by simpa [maxMonomialNorm] using ht
  | q :: L, h => by
    simp only [maxMonomialNorm, List.map_cons, List.foldr_cons]
    exact max_lt (h q (by simp)) (maxMonomialNorm_lt x ht L fun p hp => h p (by simp [hp]))

theorem exists_mem_maxMonomialNorm_eq {r : ℕ} (x : Fin r → R) : ∀ (L : List ((Fin r → ℕ) × R)), 0 < maxMonomialNorm w L x →
    ∃ p ∈ L, maxMonomialNorm w L x = w ((monomial x p.1 : R) : Ω)
  | [], h => by simp [maxMonomialNorm] at h
  | q :: L, h => by
    simp only [maxMonomialNorm, List.map_cons, List.foldr_cons] at h ⊢
    rcases le_total (w ((monomial x q.1 : R) : Ω)) ((L.map fun p => w ((monomial x p.1 : R) : Ω)).foldr max 0) with hle | hle
    · rw [max_eq_right hle] at h ⊢
      obtain ⟨p, hp, e⟩ := exists_mem_maxMonomialNorm_eq x L h
      exact ⟨p, by simp [hp], e⟩
    · rw [max_eq_left hle]; exact ⟨q, by simp, rfl⟩

theorem valuation_monomialListSum_le_maxMonomialNorm {r : ℕ} (x : Fin r → R) (hR1 : ∀ f : R, w (f : Ω) ≤ 1) :
    ∀ (L : List ((Fin r → ℕ) × R)), w ((monomialListSum L x : R) : Ω) ≤ maxMonomialNorm w L x
  | [] => by simp [monomialListSum, maxMonomialNorm]
  | q :: L => by
    have ih := valuation_monomialListSum_le_maxMonomialNorm x hR1 L
    simp only [monomialListSum, maxMonomialNorm, List.map_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    push_cast
    refine (w.map_add _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (hR1 _)
    · exact_mod_cast ih

theorem monomialListSum_eq_filter {r : ℕ} (x : Fin r → R) (L : List ((Fin r → ℕ) × R)) (α₀ : Fin r → ℕ) :
    monomialListSum L x = ((L.filter fun p => p.1 = α₀).map (·.2)).sum * monomial x α₀ +
      monomialListSum (L.filter fun p => ¬ p.1 = α₀) x := by
  induction L with
  | nil => simp [monomialListSum]
  | cons q L ih =>
    simp only [monomialListSum] at ih ⊢
    by_cases hq : q.1 = α₀
    · simp [hq, ih, add_mul, add_assoc]
    · simp [hq, ih]; ring

end

end Desingularization.LogResolution.PushedBall.MonomialNorm
