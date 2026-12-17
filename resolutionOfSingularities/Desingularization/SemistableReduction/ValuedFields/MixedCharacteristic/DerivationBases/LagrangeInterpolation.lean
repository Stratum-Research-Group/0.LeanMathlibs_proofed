import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.ApproxEmbedding
open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

noncomputable def lagrangeInterpolation (k : Type*) [Field k] (p c : ℕ) : k[X] :=
  Lagrange.basis (Finset.range p) (fun j : ℕ => (j : k)) c

noncomputable def node (k : Type*) [Field k] (p : ℕ) : k[X] := ∏ j ∈ Finset.range p, (X - C (j : k))

noncomputable def evalPoly (k : Type*) [Field k] {n p : ℕ} (a : Fin n → Fin p) : MvPolynomial (Fin n) k :=
  ∏ i, aeval (MvPolynomial.X i : MvPolynomial (Fin n) k) (lagrangeInterpolation k p (a i))

theorem injOn_natCast [CharZero k] (p : ℕ) : Set.InjOn (fun j : ℕ => (j : k)) (Finset.range p : Set ℕ) :=
  fun _ _ _ _ h => Nat.cast_injective h

theorem sum_lagrange [CharZero k] {p : ℕ} (hp : 0 < p) : ∑ c : Fin p, lagrangeInterpolation k p c = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun c => lagrangeInterpolation k p c) p]
  exact Lagrange.sum_basis (injOn_natCast p) ⟨0, Finset.mem_range.2 hp⟩

theorem sum_eigenProjectionPoly [CharZero k] {n p : ℕ} (hp : 0 < p) : ∑ a : Fin n → Fin p, evalPoly k a = 1 := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin p)))
    (fun i c => aeval (MvPolynomial.X i : MvPolynomial (Fin n) k) (lagrangeInterpolation k p c))
  rw [Fintype.piFinset_univ] at this
  unfold evalPoly
  rw [← this]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← map_sum, sum_lagrange hp, map_one]

theorem lagrange_eq (p c : ℕ) : lagrangeInterpolation k p c =
    C (∏ j ∈ (Finset.range p).erase c, ((c : k) - (j : k))⁻¹) *
      ∏ j ∈ (Finset.range p).erase c, (X - C (j : k)) := by
  unfold lagrangeInterpolation Lagrange.basis Lagrange.basisDivisor
  rw [Finset.prod_mul_distrib, map_prod]

theorem sub_mul_lagrange {p c : ℕ} (hc : c < p) : (X - C (c : k)) * lagrangeInterpolation k p c =
    C (∏ j ∈ (Finset.range p).erase c, ((c : k) - (j : k))⁻¹) * node k p := by
  rw [lagrange_eq, mul_left_comm, node, Finset.mul_prod_erase _ (fun j : ℕ => (X - C (j : k)))
    (Finset.mem_range.2 hc)]

variable {v : Valuation K ℝ≥0}

theorem valuation_algebraMap_natCast (m : ℕ) : v (algebraMap k K (m : k)) ≤ 1 := by
  rw [map_natCast]; exact valuation_natCast_le_one v m

theorem valuation_algebraMap_inv {p : ℕ} (hp : p.Prime) (hv : v (p : K) < 1) {a b : ℕ} (ha : a < p) (hb : b < p)
    (hab : a ≠ b) : v (algebraMap k K ((a : k) - (b : k))⁻¹) = 1 := by
  rw [map_inv₀, map_sub, map_natCast, map_natCast, map_inv₀, valuation_sub_eq_one hp hv ha hb hab, inv_one]

section
variable {n p : ℕ} (hp : p.Prime) (hv : v (p : K) < 1) {T : Fin n → Module.End k K}
  (hc : ∀ i j, T i * T j = T j * T i) {E : ℝ≥0} (hE : 1 ≤ E) (hT : ∀ i, HasOpNormLe v (T i) E)
include hp hv hE hT

theorem isApproxEigen_of_factor {g : K} {ε : ℝ≥0} {i : Fin n} {b : ℕ} (hg : v (T i g - (b : k) • g) ≤ ε * E * v g)
    {c j : ℕ} (hcp : c < p) (hjp : j < p) (hcj : c ≠ j) :
    ApproxEmbedding v g ε (aeval (T i) (Lagrange.basisDivisor (c : k) (j : k)))
      (Polynomial.eval (b : k) (Lagrange.basisDivisor (c : k) (j : k))) E := by
  have hu := valuation_algebraMap_inv (k := k) hp hv hcp hjp hcj
  have h1 : ∀ h, aeval (T i) (Lagrange.basisDivisor (c : k) (j : k)) h =
      ((c : k) - (j : k))⁻¹ • (T i h - (j : k) • h) := by
    intro h
    simp [Lagrange.basisDivisor, Algebra.algebraMap_eq_smul_one]
    rw [Algebra.smul_def (j : k) h, map_natCast]
  refine ⟨hE, ?_, fun h => ?_, ?_⟩
  · simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, Polynomial.eval_X]
    rw [map_mul, map_mul, hu, one_mul, map_sub]
    exact (v.map_sub _ _).trans (max_le (valuation_algebraMap_natCast b) (valuation_algebraMap_natCast j))
  · rw [h1, Algebra.smul_def, map_mul, hu, one_mul]
    refine (v.map_sub _ _).trans (max_le (hT i h) ?_)
    rw [Algebra.smul_def, map_mul]
    exact mul_le_mul' ((valuation_algebraMap_natCast j).trans hE) le_rfl
  · rw [h1]
    have : ((c : k) - (j : k))⁻¹ • (T i g - (j : k) • g) -
        Polynomial.eval (b : k) (Lagrange.basisDivisor (c : k) (j : k)) • g =
        ((c : k) - (j : k))⁻¹ • (T i g - (b : k) • g) := by
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, Polynomial.eval_X, mul_smul, sub_smul, smul_sub]
      abel
    rw [this, Algebra.smul_def, map_mul, hu, one_mul]
    exact hg

theorem isApproxEigen_lagrange {g : K} {ε : ℝ≥0} {i : Fin n} {b : ℕ} (hg : v (T i g - (b : k) • g) ≤ ε * E * v g)
    {c : ℕ} (hcp : c < p) :
    ApproxEmbedding v g ε (aeval (T i) (lagrangeInterpolation k p c)) (Polynomial.eval (b : k) (lagrangeInterpolation k p c)) (E ^ (p - 1)) := by
  have := ApproxEmbedding.prod (v := v) (g := g) (ε := ε) (aeval (T i)) ((Finset.range p).erase c)
    (fun j : ℕ => Lagrange.basisDivisor (c : k) (j : k))
    (fun j : ℕ => Polynomial.eval (b : k) (Lagrange.basisDivisor (c : k) (j : k))) (fun _ => E) (fun j hj => by
      rw [Finset.mem_erase, Finset.mem_range] at hj
      exact isApproxEigen_of_factor hp hv hE hT hg hcp hj.2 (Ne.symm hj.1))
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_range.2 hcp), Finset.card_range,
    ← eval_prod] at this
  exact this

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
