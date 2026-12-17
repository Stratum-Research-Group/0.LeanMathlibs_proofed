import Desingularization.SemistableReduction.StableCharts.ToricRefinement
open scoped NNReal
open MvPolynomial
namespace Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

theorem eval₂_mul_eq_pow_mul_of_isHomogeneous {σ : Type*} [Fintype σ] {R S : Type*} [CommSemiring R] [CommSemiring S]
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

def evalMonomial {M : Type*} [CommMonoid M] {r : ℕ} (x : Fin r → M) (α : Fin r → ℕ) : M := ∏ i, x i ^ α i

theorem evalMonomial_add_single {M : Type*} [CommMonoid M] {r : ℕ} (x : Fin r → M) (α : Fin r → ℕ) (i : Fin r) :
    evalMonomial x (α + Pi.single i 1) = evalMonomial x α * x i := by
  classical
  unfold evalMonomial
  simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) {R : Subalgebra k Ω}

theorem coe_evalMonomial {r : ℕ} (x : Fin r → R) (α : Fin r → ℕ) :
    ((evalMonomial x α : R) : Ω) = evalMonomial (fun i => (x i : Ω)) α := by
  unfold evalMonomial; push_cast; rfl

def listEval {r : ℕ} (L : List ((Fin r → ℕ) × R)) (x : Fin r → R) : R := (L.map fun p => p.2 * evalMonomial x p.1).sum

noncomputable def listMaxNorm {r : ℕ} (L : List ((Fin r → ℕ) × R)) (x : Fin r → R) : ℝ≥0 :=
  (L.map fun p => w ((evalMonomial x p.1 : R) : Ω)).foldr max 0

theorem le_listMaxNorm_of_mem {r : ℕ} (x : Fin r → R) : ∀ (L : List ((Fin r → ℕ) × R)) p, p ∈ L →
    w ((evalMonomial x p.1 : R) : Ω) ≤ listMaxNorm w L x
  | [], _, h => by simp at h
  | q :: L, p, h => by
    simp only [listMaxNorm, List.map_cons, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_listMaxNorm_of_mem x L p h).trans (le_max_right _ _)

theorem listMaxNorm_lt {r : ℕ} (x : Fin r → R) {t : ℝ≥0} (ht : 0 < t) : ∀ (L : List ((Fin r → ℕ) × R)),
    (∀ p ∈ L, w ((evalMonomial x p.1 : R) : Ω) < t) → listMaxNorm w L x < t
  | [], _ => by simpa [listMaxNorm] using ht
  | q :: L, h => by
    simp only [listMaxNorm, List.map_cons, List.foldr_cons]
    exact max_lt (h q (by simp)) (listMaxNorm_lt x ht L fun p hp => h p (by simp [hp]))

theorem exists_mem_listMaxNorm_eq {r : ℕ} (x : Fin r → R) : ∀ (L : List ((Fin r → ℕ) × R)), 0 < listMaxNorm w L x →
    ∃ p ∈ L, listMaxNorm w L x = w ((evalMonomial x p.1 : R) : Ω)
  | [], h => by simp [listMaxNorm] at h
  | q :: L, h => by
    simp only [listMaxNorm, List.map_cons, List.foldr_cons] at h ⊢
    rcases le_total (w ((evalMonomial x q.1 : R) : Ω)) ((L.map fun p => w ((evalMonomial x p.1 : R) : Ω)).foldr max 0) with hle | hle
    · rw [max_eq_right hle] at h ⊢
      obtain ⟨p, hp, e⟩ := exists_mem_listMaxNorm_eq x L h
      exact ⟨p, by simp [hp], e⟩
    · rw [max_eq_left hle]; exact ⟨q, by simp, rfl⟩

theorem valuation_listEval_le {r : ℕ} (x : Fin r → R) (hR1 : ∀ f : R, w (f : Ω) ≤ 1) :
    ∀ (L : List ((Fin r → ℕ) × R)), w ((listEval L x : R) : Ω) ≤ listMaxNorm w L x
  | [] => by simp [listEval, listMaxNorm]
  | q :: L => by
    have ih := valuation_listEval_le x hR1 L
    simp only [listEval, listMaxNorm, List.map_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    push_cast
    refine (w.map_add _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (hR1 _)
    · exact_mod_cast ih

theorem listEval_eq_mul_evalMonomial_add_filter_ne {r : ℕ} (x : Fin r → R) (L : List ((Fin r → ℕ) × R)) (α₀ : Fin r → ℕ) :
    listEval L x = ((L.filter fun p => p.1 = α₀).map (·.2)).sum * evalMonomial x α₀ +
      listEval (L.filter fun p => ¬ p.1 = α₀) x := by
  induction L with
  | nil => simp [listEval]
  | cons q L ih =>
    simp only [listEval] at ih ⊢
    by_cases hq : q.1 = α₀
    · simp [hq, ih, add_mul, add_assoc]
    · simp [hq, ih]; ring

end

end Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials
