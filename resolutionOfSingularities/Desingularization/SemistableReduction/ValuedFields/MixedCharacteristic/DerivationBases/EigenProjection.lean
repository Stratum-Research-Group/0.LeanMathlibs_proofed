import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.LagrangeInterpolation
open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

noncomputable def operatorEval {n p : ℕ} (T : Fin n → Module.End k K) (hc : ∀ i j, T i * T j = T j * T i)
    (a : Fin n → Fin p) : Module.End k K := eval T hc (evalPoly k a)

theorem sum_eigenProjection [CharZero k] {n p : ℕ} (hp : 0 < p) (T : Fin n → Module.End k K)
    (hc : ∀ i j, T i * T j = T j * T i) : ∑ a : Fin n → Fin p, operatorEval T hc a = 1 := by
  unfold operatorEval
  rw [← map_sum, sum_eigenProjectionPoly hp, map_one]

theorem prod_eval_lagrange [CharZero k] {n p : ℕ} (a b : Fin n → Fin p) :
    ∏ i, Polynomial.eval (((b i : ℕ) : k)) (lagrangeInterpolation k p (a i)) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun i _ => ?_
    exact Lagrange.eval_basis_self (v := fun j : ℕ => (j : k)) (injOn_natCast p)
      (Finset.mem_range.2 (a i).2)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact Lagrange.eval_basis_of_ne (v := fun j : ℕ => (j : k)) (fun h' => hi (Fin.ext h'))
      (Finset.mem_range.2 (b i).2)

section
variable {n p : ℕ} (hp : p.Prime) (hv : v (p : K) < 1) {T : Fin n → Module.End k K}
  (hc : ∀ i j, T i * T j = T j * T i) {E : ℝ≥0} (hE : 1 ≤ E) (hT : ∀ i, HasOpNormLe v (T i) E)
include hp hv hE hT

theorem isApproxEigen_projection_restrict (s : Finset (Fin n)) {g : K} {ε : ℝ≥0} (a b : Fin n → Fin p)
    (hg : ∀ i, v (T i g - (((b i : ℕ) : k)) • g) ≤ ε * E * v g) :
    ApproxEmbedding v g ε (eval T hc (∏ i ∈ s, aeval (MvPolynomial.X i : MvPolynomial (Fin n) k) (lagrangeInterpolation k p (a i))))
      (∏ i ∈ s, Polynomial.eval (((b i : ℕ) : k)) (lagrangeInterpolation k p (a i))) (E ^ ((p - 1) * s.card)) := by
  have := ApproxEmbedding.prod (v := v) (g := g) (ε := ε) (eval T hc) s
    (fun i => aeval (MvPolynomial.X i : MvPolynomial (Fin n) k) (lagrangeInterpolation k p (a i)))
    (fun i => Polynomial.eval (((b i : ℕ) : k)) (lagrangeInterpolation k p (a i))) (fun _ => E ^ (p - 1)) (fun i _ => by
      rw [eval_aeval]
      exact isApproxEigen_lagrange hp hv hE hT (hg i) (a i).2)
  rwa [Finset.prod_const, ← pow_mul] at this

theorem eigenProjection_approx [CharZero k] {g : K} {ε : ℝ≥0} (a b : Fin n → Fin p)
    (hg : ∀ i, v (T i g - (((b i : ℕ) : k)) • g) ≤ ε * E * v g) :
    v (operatorEval T hc a g - if a = b then g else 0) ≤ ε * E ^ (n * (p - 1)) * v g := by
  have := (isApproxEigen_projection_restrict hp hv hc hE hT Finset.univ a b hg).app
  rw [prod_eval_lagrange, Finset.card_univ, Fintype.card_fin, mul_comm (p - 1) n] at this
  have h2 : ((if a = b then 1 else 0 : k)) • g = if a = b then g else 0 := by
    split_ifs <;> simp
  rw [h2] at this
  exact this

theorem eigenProjection_comp (a : Fin n → Fin p) : HasOpNormLe v (operatorEval T hc a) (E ^ (n * (p - 1))) := by
  have := (isApproxEigen_projection_restrict hp hv hc hE hT Finset.univ (g := 0) (ε := 0) a a (by simp)).op
  rwa [Finset.card_univ, Fintype.card_fin, mul_comm (p - 1) n] at this

theorem sub_eigenProjection_comp (hSH : ∀ i, HasOpNormLe v (aeval (T i) (node k p)) (v (p : K) * E ^ (4 * p)))
    (a : Fin n → Fin p) (i : Fin n) (h : K) :
    v (T i (operatorEval T hc a h) - (((a i : ℕ) : k)) • operatorEval T hc a h) ≤
      v (p : K) * E ^ (4 * p + n * (p - 1)) * v h := by
  set u : k := ∏ j ∈ (Finset.range p).erase (a i : ℕ), (((a i : ℕ) : k) - (j : k))⁻¹ with hu
  set rest : MvPolynomial (Fin n) k := ∏ i' ∈ Finset.univ.erase i,
    aeval (MvPolynomial.X i' : MvPolynomial (Fin n) k) (lagrangeInterpolation k p (a i')) with hrest
  have h1 : (MvPolynomial.X i - MvPolynomial.C (((a i : ℕ) : k))) * evalPoly k a =
      aeval (MvPolynomial.X i : MvPolynomial (Fin n) k) (C u * node k p) * rest := by
    rw [← sub_mul_lagrange (a i).2, map_mul, mul_assoc, hrest,
      Finset.mul_prod_erase Finset.univ
        (fun i' => aeval (MvPolynomial.X i' : MvPolynomial (Fin n) k) (lagrangeInterpolation k p (a i')))
        (Finset.mem_univ i)]
    simp [evalPoly]
  have h2 : T i (operatorEval T hc a h) - (((a i : ℕ) : k)) • operatorEval T hc a h =
      u • aeval (T i) (node k p) (eval T hc rest h) := by
    have := congrArg (fun P => eval T hc P h) h1
    simp only [map_mul, map_sub, eval_X, eval_aeval, Module.End.mul_apply, LinearMap.sub_apply] at this
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, aeval_C] at this
    rw [Algebra.smul_def (((a i : ℕ) : k)) (operatorEval T hc a h), map_natCast]
    simpa [operatorEval, Algebra.algebraMap_eq_smul_one] using this
  have hvu : v (algebraMap k K u) = 1 := by
    rw [hu, map_prod, map_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hj
    exact valuation_algebraMap_inv hp hv (a i).2 hj.2 (Ne.symm hj.1)
  have h3 := (isApproxEigen_projection_restrict hp hv hc hE hT (Finset.univ.erase i) (g := 0) (ε := 0) a a (by simp)).op h
  rw [h2, Algebra.smul_def, map_mul, hvu, one_mul]
  calc v (aeval (T i) (node k p) (eval T hc rest h))
      ≤ v (p : K) * E ^ (4 * p) * v (eval T hc rest h) := hSH i _
    _ ≤ v (p : K) * E ^ (4 * p) * (E ^ ((p - 1) * (Finset.univ.erase i).card) * v h) := by
        gcongr
    _ = v (p : K) * E ^ (4 * p + (p - 1) * (Finset.univ.erase i).card) * v h := by
        rw [pow_add]; ring
    _ ≤ v (p : K) * E ^ (4 * p + n * (p - 1)) * v h := by
        have h5 : (p - 1) * (Finset.univ.erase i).card ≤ n * (p - 1) := by
          rw [mul_comm n]
          exact Nat.mul_le_mul_left _ ((Finset.card_le_univ _).trans (by simp))
        have h6 := pow_le_pow_right₀ hE (Nat.add_le_add_left h5 (4 * p))
        gcongr

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
