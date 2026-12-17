import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CoordinatesWithTheta
noncomputable section

open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F] {ι : Type} [Fintype ι] [DecidableEq ι]

def HasIntegralCoeffs (v : Valuation F ℝ≥0) {σ : Type*} (p : MvPolynomial σ k) : Prop := ∀ d, v (algebraMap k F (p.coeff d)) ≤ 1

theorem aeval_mem_integralPolynomials_of_hasIntegralCoeffs (v : Valuation F ℝ≥0) {σ τ : Type*} (S : σ → MvPolynomial τ F) (hS : ∀ i, S i ∈ integralPolynomials v τ)
    (p : MvPolynomial σ k) (hp : HasIntegralCoeffs v p) : MvPolynomial.aeval S p ∈ integralPolynomials v τ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (hS i) _)
  rw [MvPolynomial.algebraMap_apply]
  exact C_mem_integralPolynomials v (hp d)

theorem exists_near_solution_of_hasIntegralCoeffs {v : Valuation F ℝ≥0} (hH : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselNewtonMultivariate k F v)
    {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F)
    (γ : F) (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a : ι → Fin r → ℕ)
    (q : ι → F) (δ : ℝ≥0) (hΓi : HasIntegralCoeffs v Γ) (hgi : ∀ i, HasIntegralCoeffs v (g i)) (hhi : ∀ i, HasIntegralCoeffs v (h i))
    (hθ : v pθ ≤ 1) (hpt : ∀ j, v (pt j) ≤ 1) (hpν : ∀ j, v (pν j) ≤ 1)
    (hq : ∀ i, v (q i) ≤ 1) (hγ : aeval (basePoint pθ pt) (pderiv (.inl ()) Γ) = γ) (hγ1 : v γ = 1)
    (h0 : aeval (basePoint pθ pt) Γ = 0)
    (hi : ∀ i, v (aeval (basePoint pθ pt) (g i) - q i * aeval (basePoint pθ pt) (h i)) ≤ δ)
    (hδ : δ < v (jacobianSchurComplement xi pθ pt pν γ Γ g h a q).det ^ 2) :
    ∃ (y : F) (e : ι → F), aeval (perturbedPoint pt pν y e) Γ = 0 ∧
      (∀ i, aeval (perturbedPoint pt pν y e) (g i) * ∏ l, (1 + e (xi l)) ^ a i l = q i * aeval (perturbedPoint pt pν y e) (h i)) ∧
      v (y - pθ) * v (jacobianSchurComplement xi pθ pt pν γ Γ g h a q).det ≤ δ ∧
      ∀ j, v (e j) * v (jacobianSchurComplement xi pθ pt pν γ Γ g h a q).det ≤ δ := by
  classical
  have hγ0 : γ ≠ 0 := by intro h; rw [h, map_zero] at hγ1; exact zero_ne_one hγ1
  have hS : ∀ o, coordinateSubst (F := F) pt pν o ∈ integralPolynomials v (Unit ⊕ ι) := by
    intro o; rcases o with u | j
    · exact X_mem_integralPolynomials v _
    · exact add_mem (C_mem_integralPolynomials v (hpt j)) (mul_mem (C_mem_integralPolynomials v (hpν j)) (X_mem_integralPolynomials v _))
  have hmf : ∀ i, monomialFactor (F := F) xi (a i) ∈ integralPolynomials v (Unit ⊕ ι) := fun i =>
    prod_mem fun l _ => pow_mem (add_mem (one_mem _) (X_mem_integralPolynomials v _)) _
  have hint : ∀ o, systemEquations xi pt pν γ Γ g h a q o ∈ integralPolynomials v (Unit ⊕ ι) := by
    intro o; rcases o with u | i
    · exact mul_mem (C_mem_integralPolynomials v (by rw [map_inv₀, hγ1, inv_one])) (aeval_mem_integralPolynomials_of_hasIntegralCoeffs v _ hS _ hΓi)
    · exact sub_mem (mul_mem (aeval_mem_integralPolynomials_of_hasIntegralCoeffs v _ hS _ (hgi i)) (hmf i))
        (mul_mem (C_mem_integralPolynomials v (hq i)) (aeval_mem_integralPolynomials_of_hasIntegralCoeffs v _ hS _ (hhi i)))
  have hm : ∀ i, eval (basePointUnknowns pθ) (monomialFactor (F := F) xi (a i)) = 1 := fun i => by simp [eval_monomialFactor, basePointUnknowns]
  obtain ⟨Y, hY, hYd⟩ := exists_common_root_of_lt_jacobian_det_sq v hH (systemEquations xi pt pν γ Γ g h a q) (basePointUnknowns pθ) δ
    (fun i => (mem_integralPolynomials_iff v).1 (hint i)) (fun j => by rcases j with u | j <;> simp [basePointUnknowns, hθ])
    (fun i => by
      rcases i with u | i
      · simp only [systemEquations, map_mul, eval_C, eval_basePointUnknowns_aeval_coordinateSubst, h0, mul_zero, map_zero]; exact zero_le
      · simp only [systemEquations, map_sub, map_mul, eval_C, eval_basePointUnknowns_aeval_coordinateSubst, hm, mul_one]; exact hi i)
    (by rwa [det_jacobian_systemEquations xi pθ pt pν γ Γ g h a q hγ hγ0])
  rw [det_jacobian_systemEquations xi pθ pt pν γ Γ g h a q hγ hγ0] at hYd
  have hev : ∀ p : MvPolynomial (Unit ⊕ ι) k, eval Y (aeval (coordinateSubst pt pν) p) =
      aeval (perturbedPoint pt pν (Y (.inl ())) fun j => Y (.inr j)) p := fun p => eval_aeval_coordinateSubst pt pν Y p
  refine ⟨Y (.inl ()), fun j => Y (.inr j), ?_, fun i => ?_, ?_, fun j => ?_⟩
  · have := hY (.inl ()); simp only [systemEquations, map_mul, eval_C, hev] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hγ0)
  · have := hY (.inr i); simp only [systemEquations, map_sub, map_mul, eval_C, hev, eval_monomialFactor] at this
    exact sub_eq_zero.1 this
  · simpa [basePointUnknowns] using hYd (.inl ())
  · simpa [basePointUnknowns] using hYd (.inr j)

def univariateAt (s : ι → F) (Γ : MvPolynomial (Unit ⊕ ι) k) : Polynomial F :=
  aeval (Sum.elim (fun _ => Polynomial.X) fun j => Polynomial.C (s j)) Γ

theorem eval_univariateAt (s : ι → F) (Γ : MvPolynomial (Unit ⊕ ι) k) (z : F) :
    (univariateAt s Γ).eval z = aeval (Sum.elim (fun _ => z) s) Γ := by
  unfold univariateAt
  induction Γ using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rcases i with u | j <;> simp

theorem derivative_univariateAt (s : ι → F) (Γ : MvPolynomial (Unit ⊕ ι) k) :
    Polynomial.derivative (univariateAt s Γ) = univariateAt s (pderiv (.inl ()) Γ) := by
  unfold univariateAt
  induction Γ using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.derivative_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      MvPolynomial.aeval_X]
    rcases i with u | j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]

theorem valuation_coeff_univariateAt_le_one (v : Valuation F ℝ≥0) (s : ι → F) (hs : ∀ j, v (s j) ≤ 1) (Γ : MvPolynomial (Unit ⊕ ι) k)
    (hΓ : HasIntegralCoeffs v Γ) (n : ℕ) : v ((univariateAt s Γ).coeff n) ≤ 1 := by
  have h : univariateAt s Γ ∈ Polynomial.lifts v.integer.subtype := by
    rw [univariateAt, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun i _ => pow_mem ?_ _)
    · rw [Polynomial.algebraMap_apply]
      exact Polynomial.C_mem_lifts v.integer.subtype ⟨_, hΓ d⟩
    · rcases i with u | j
      · exact Polynomial.X_mem_lifts _
      · exact Polynomial.C_mem_lifts v.integer.subtype ⟨_, hs j⟩
  obtain ⟨a, ha⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h n
  rw [← ha]; exact a.2

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems
