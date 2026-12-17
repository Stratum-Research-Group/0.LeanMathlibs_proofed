import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralOverIdeal
open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

variable {A : Type u} [CommRing A]

private theorem coeff_mul_monomial_of_le (q : A[X]) {k n : ℕ} (hk : k ≤ n) (r : A) :
    (q * monomial k r).coeff n = q.coeff (n - k) * r := by
  conv_lhs => rw [show n = (n - k) + k by omega]
  exact coeff_mul_monomial q k (n - k) r

theorem isIntegralOverIdeal_of_mem_integralClosureIdeal (I : Ideal A) (x : A) (h : x ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.integralClosureIdeal I) : IsIntegralOverIdeal I x := by
  obtain ⟨p, hp, hpx⟩ := h
  set n := p.natDegree with hn
  refine ⟨n, fun i => ((p.coeff (n - i) : reesAlgebra I) : A[X]).coeff i,
    fun i => (mem_reesAlgebra_iff I _).1 (p.coeff (n - i)).2 i, ?_⟩
  have h1 := congrArg (fun q : A[X] => q.coeff n) hpx
  simp only [eval₂_eq_sum_range, finsetSum_coeff, coeff_zero] at h1
  rw [Finset.sum_range_succ] at h1
  have hlast : ((p.coeff n : reesAlgebra I) : A[X]) = 1 := by
    have : p.coeff n = 1 := hp
    rw [this]; rfl
  have hterm : ∀ k ≤ n, (algebraMap (reesAlgebra I) A[X] (p.coeff k) * monomial 1 x ^ k).coeff n
      = ((p.coeff k : reesAlgebra I) : A[X]).coeff (n - k) * x ^ k := by
    intro k hk
    rw [monomial_pow, one_mul]
    exact coeff_mul_monomial_of_le _ hk _
  rw [hterm n le_rfl, hlast, Nat.sub_self, Polynomial.coeff_one_zero, one_mul] at h1
  rw [← h1, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  dsimp only
  rw [hterm i hi', show n - (n - i) = i by omega]

theorem mem_integralClosureIdeal_of_isIntegralOverIdeal (I : Ideal A) (x : A) (h : IsIntegralOverIdeal I x) : x ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.integralClosureIdeal I := by
  obtain ⟨n, c, hc, he⟩ := h
  let b : Fin n → reesAlgebra I := fun i =>
    ⟨monomial (n - i) (c (n - i)), reesAlgebra.monomial_mem.2 (hc _)⟩
  refine ⟨X ^ n + ∑ i : Fin n, C (b i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
  have e : ∀ i : Fin n, algebraMap (reesAlgebra I) A[X] (b i) * monomial 1 x ^ (i : ℕ)
      = monomial n (c (n - i) * x ^ (i : ℕ)) := by
    intro i
    show monomial (n - i) (c (n - i)) * monomial 1 x ^ (i : ℕ) = _
    rw [monomial_pow, one_mul, monomial_mul_monomial, Nat.sub_add_cancel i.2.le]
  simp only [e]
  rw [monomial_pow, one_mul, ← map_sum, ← map_add,
    Fin.sum_univ_eq_sum_range (fun i => c (n - i) * x ^ i) n, he, map_zero]

theorem mem_integralClosureIdeal_iff_isIntegralOverIdeal (I : Ideal A) (x : A) : x ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.integralClosureIdeal I ↔ IsIntegralOverIdeal I x :=
  ⟨isIntegralOverIdeal_of_mem_integralClosureIdeal I x, mem_integralClosureIdeal_of_isIntegralOverIdeal I x⟩

theorem IsIntegralOverIdeal.map {B : Type u} [CommRing B] (φ : A →+* B) {I : Ideal A} {x : A} (h : IsIntegralOverIdeal I x) :
    IsIntegralOverIdeal (I.map φ) (φ x) := by
  obtain ⟨n, c, hc, he⟩ := h
  refine ⟨n, fun i => φ (c i), fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ (hc i)
  · have := congrArg φ he
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this

theorem IsIntegralOverIdeal.of_mem {I : Ideal A} {x : A} (hx : x ∈ I) : IsIntegralOverIdeal I x := by
  refine ⟨1, fun i => if i = 1 then -x else 0, fun i => ?_, by simp⟩
  dsimp only
  split_ifs with h
  · subst h; rw [pow_one]; exact I.neg_mem hx
  · exact zero_mem _

def integralClosureIdeal (I : Ideal A) : Ideal A where
  carrier := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.integralClosureIdeal I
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

theorem coe_integralClosureIdeal (I : Ideal A) : (integralClosureIdeal I : Set A) = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.integralClosureIdeal I := rfl

theorem mem_integralClosureIdeal_iff (I : Ideal A) (x : A) : x ∈ integralClosureIdeal I ↔ IsIntegralOverIdeal I x := mem_integralClosureIdeal_iff_isIntegralOverIdeal I x

theorem le_integralClosureIdeal (I : Ideal A) : I ≤ integralClosureIdeal I := fun x hx =>
  (mem_integralClosureIdeal_iff I x).2 (IsIntegralOverIdeal.of_mem hx)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
