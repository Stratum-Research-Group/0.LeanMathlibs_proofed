import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralOverIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

variable {A : Type u} [CommRing A]

theorem integral_equation_mul_left (s x : A) (n : ℕ) (c : ℕ → A)
    (h : x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i = 0) :
    (s * x) ^ n + ∑ i ∈ Finset.range n, (s ^ (n - i) * c (n - i)) * (s * x) ^ i = 0 := by
  have hs : ∀ i ∈ Finset.range n, (s ^ (n - i) * c (n - i)) * (s * x) ^ i = s ^ n * (c (n - i) * x ^ i) := by
    intro i hi
    have e : s ^ n = s ^ (n - i) * s ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
    rw [e, mul_pow]
    ring
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum, mul_pow, ← mul_add, h, mul_zero]

private theorem coeff_mul_monomial_of_le (q : A[X]) {k n : ℕ} (hk : k ≤ n) (r : A) :
    (q * monomial k r).coeff n = q.coeff (n - k) * r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, add_comm k d, coeff_mul_monomial]

theorem integral_of_mem_integralClosureSet (I : Ideal A) (x : A) (h : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I) : IsIntegralOverIdeal I x := by
  change IsIntegral (reesAlgebra I) (monomial 1 x : A[X]) at h
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p.natDegree, fun j => ((p.coeff (p.natDegree - j) : reesAlgebra I) : A[X]).coeff j,
    fun j => (mem_reesAlgebra_iff I _).1 (p.coeff (p.natDegree - j)).2 j, ?_⟩
  have h1 : aeval (monomial 1 x : A[X]) p = 0 := he
  rw [aeval_eq_sum_range] at h1
  have h2 := congrArg (fun q : A[X] => q.coeff p.natDegree) h1
  simp only [finsetSum_coeff, coeff_zero] at h2
  have term : ∀ i ∈ Finset.range (p.natDegree + 1),
      (p.coeff i • (monomial 1 x : A[X]) ^ i).coeff p.natDegree =
        ((p.coeff i : reesAlgebra I) : A[X]).coeff (p.natDegree - i) * x ^ i := by
    intro i hi
    rw [Algebra.smul_def, monomial_pow, one_mul]
    exact coeff_mul_monomial_of_le _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _
  rw [Finset.sum_congr rfl term, Finset.sum_range_succ, Nat.sub_self, hp.coeff_natDegree] at h2
  rw [← h2, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only
    rw [Nat.sub_sub_self (Finset.mem_range.mp hi).le]
  · simp

theorem mem_integralClosureSet_of_integral (I : Ideal A) (x : A) (h : IsIntegralOverIdeal I x) : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I := by
  obtain ⟨n, c, hc, he⟩ := h
  change IsIntegral (reesAlgebra I) (monomial 1 x : A[X])
  let b : ℕ → reesAlgebra I := fun i => ⟨monomial (n - i) (c (n - i)), by
    rw [mem_reesAlgebra_iff]
    intro j
    rw [Polynomial.coeff_monomial_apply]
    split_ifs with hj
    · subst hj
      exact hc _
    · exact Submodule.zero_mem _⟩
  refine ⟨X ^ n + ∑ i ∈ Finset.range n, C (b i) * X ^ i, ?_, ?_⟩
  · apply monic_X_pow_add
    rw [Finset.sum_range (fun i => C (b i) * X ^ i)]
    exact degree_sum_fin_lt (fun i : Fin n => b i)
  · have key : ∀ i ∈ Finset.range n,
        algebraMap (reesAlgebra I) A[X] (b i) * (monomial 1 x : A[X]) ^ i =
          monomial n (c (n - i) * x ^ i) := by
      intro i hi
      change (monomial (n - i) (c (n - i)) : A[X]) * _ = _
      rw [monomial_pow, one_mul, monomial_mul_monomial,
        Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [Finset.sum_congr rfl key, monomial_pow, one_mul, ← map_sum (monomial n),
      ← map_add (monomial n), he, map_zero]

theorem mem_integralClosureSet_iff (I : Ideal A) (x : A) : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I ↔ IsIntegralOverIdeal I x := by
  exact ⟨integral_of_mem_integralClosureSet I x, mem_integralClosureSet_of_integral I x⟩

theorem IsIntegralOverIdeal.map {B : Type u} [CommRing B] (φ : A →+* B) {I : Ideal A} {x : A} (h : IsIntegralOverIdeal I x) :
    IsIntegralOverIdeal (I.map φ) (φ x) := by
  obtain ⟨n, c, hc, he⟩ := h
  refine ⟨n, fun i => φ (c i), fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem φ (hc i)
  · have := congrArg φ he
    rw [map_add, map_sum, map_zero] at this
    simpa only [map_mul, map_pow] using this

theorem IsIntegralOverIdeal.of_mem {I : Ideal A} {x : A} (hx : x ∈ I) : IsIntegralOverIdeal I x := by
  refine ⟨1, fun i => (-x) ^ i, fun i => Ideal.pow_mem_pow (neg_mem hx) i, ?_⟩
  simp

def integralClosureIdeal (I : Ideal A) : Ideal A where
  carrier := Desingularization.FunctorialResolution.Ingredients.integralClosureSet I
  add_mem' := fun {x y} hx hy => by
    show IsIntegral _ _
    rw [show (monomial 1 (x + y) : A[X]) = monomial 1 x + monomial 1 y from (monomial 1).map_add x y]
    exact IsIntegral.add hx hy
  zero_mem' := by
    show IsIntegral _ _
    rw [(monomial 1).map_zero]
    exact isIntegral_zero
  smul_mem' := fun r x hx => by
    show IsIntegral _ _
    have e : (monomial 1 (r • x) : A[X]) =
        algebraMap (reesAlgebra I) A[X] ⟨C r, (reesAlgebra I).algebraMap_mem r⟩ * monomial 1 x := by
      show _ = C r * monomial 1 x
      rw [C_mul_monomial, smul_eq_mul]
    rw [e]
    exact IsIntegral.mul isIntegral_algebraMap hx

theorem coe_integralClosureIdeal (I : Ideal A) : (integralClosureIdeal I : Set A) = Desingularization.FunctorialResolution.Ingredients.integralClosureSet I := rfl

theorem mem_integralClosureIdeal_iff (I : Ideal A) (x : A) : x ∈ integralClosureIdeal I ↔ IsIntegralOverIdeal I x := by
  exact mem_integralClosureSet_iff I x

theorem le_integralClosureIdeal (I : Ideal A) : I ≤ integralClosureIdeal I := by
  intro x hx
  exact (mem_integralClosureIdeal_iff I x).2 (IsIntegralOverIdeal.of_mem hx)

end Desingularization.FunctorialResolution.IntegralClosurePowers
