import Desingularization.SemistableReduction.ChartsOfValuations.ChartPointLifting
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.Charts.IntegralPolynomials

universe u

namespace Desingularization.SemistableReduction.FormalFlows.BallLemma

variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def monomialEquations {r : ℕ} (xi : Fin r → ι) (pt pν : ι → F) (γ : F) (Γ : MvPolynomial (Unit ⊕ ι) k)
    (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a b : ι → Fin r → ℕ) (q : ι → F) :
    Unit ⊕ ι → MvPolynomial (Unit ⊕ ι) F
  | .inl _ => C γ⁻¹ * aeval (scalingSubst pt pν) Γ
  | .inr i => aeval (scalingSubst pt pν) (g i) * monomialFactor xi (a i) - C (q i) * (aeval (scalingSubst pt pν) (h i) * monomialFactor xi (b i))

noncomputable def jacobianSchurComplement {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F) (γ : F)
    (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a b : ι → Fin r → ℕ)
    (q : ι → F) : Matrix ι ι F := Matrix.of fun i j =>
  (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) (g i)) - q i * aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) (h i))) * pν j
    + aeval (coordinateBasePoint pθ pt) (g i) * monomialFactorDeriv xi (a i) j - q i * (aeval (coordinateBasePoint pθ pt) (h i) * monomialFactorDeriv xi (b i) j)
    - (aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) (g i)) - q i * aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) (h i))) *
      (γ⁻¹ * (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) Γ) * pν j))

theorem det_pderiv_monomialEquations_eq_det_schurComplement {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F) (γ : F)
    (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a b : ι → Fin r → ℕ)
    (q : ι → F) (hγ : aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) Γ) = γ) (hγ0 : γ ≠ 0) :
    Matrix.det (Matrix.of fun i j => eval (unknownsBasePoint pθ) (pderiv j (monomialEquations xi pt pν γ Γ g h a b q i))) =
      (jacobianSchurComplement xi pθ pt pν γ Γ g h a b q).det := by
  have hm : ∀ c : Fin r → ℕ, eval (unknownsBasePoint pθ) (monomialFactor (F := F) xi c) = 1 := fun c => by simp [eval_monomialFactor, unknownsBasePoint]
  have e : (Matrix.of fun i j => eval (unknownsBasePoint pθ) (pderiv j (monomialEquations xi pt pν γ Γ g h a b q i))) =
      Matrix.fromBlocks 1 (Matrix.of fun _ j => γ⁻¹ * (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) Γ) * pν j))
        (Matrix.of fun i _ => aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) (g i)) -
          q i * aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) (h i)))
        (Matrix.of fun i j => (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) (g i)) -
          q i * aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) (h i))) * pν j
          + aeval (coordinateBasePoint pθ pt) (g i) * monomialFactorDeriv xi (a i) j - q i * (aeval (coordinateBasePoint pθ pt) (h i) * monomialFactorDeriv xi (b i) j)) := by
    ext i j
    rcases i with u | i <;> rcases j with u' | j
    · simp [monomialEquations, eval_unknownsBasePoint_pderiv_aeval_scalingSubst, columnScale, hγ, hγ0]
    · simp [monomialEquations, eval_unknownsBasePoint_pderiv_aeval_scalingSubst, columnScale]
    · simp [monomialEquations, Derivation.leibniz, eval_unknownsBasePoint_pderiv_aeval_scalingSubst, eval_unknownsBasePoint_pderiv_monomialFactor, hm, columnScale]
    · simp only [monomialEquations, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, map_sub, Derivation.leibniz, smul_eq_mul,
        map_add, map_mul, eval_unknownsBasePoint_pderiv_aeval_scalingSubst, eval_unknownsBasePoint_pderiv_monomialFactor, eval_unknownsBasePoint_aeval_scalingSubst, hm, pderiv_C, eval_C, columnScale,
        Sum.elim_inr, map_zero, mul_zero]
      ring
  rw [e, Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [jacobianSchurComplement, Matrix.mul_apply]

theorem exists_solution_of_newtonHenselSquareSystem {v : Valuation F ℝ≥0} (hH : Desingularization.SemistableReduction.ImmediateExtensions.NewtonHenselSquareSystem k F v)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F)
    (γ : F) (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a b : ι → Fin r → ℕ)
    (q : ι → F) (δ : ℝ≥0) (hθ : v pθ ≤ 1) (hpt : ∀ j, v (pt j) ≤ 1) (hpν : ∀ j, v (pν j) ≤ 1)
    (hq : ∀ i, v (q i) ≤ 1) (hγ : aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) Γ) = γ) (hγ1 : v γ = 1)
    (h0 : aeval (coordinateBasePoint pθ pt) Γ = 0)
    (hi : ∀ i, v (aeval (coordinateBasePoint pθ pt) (g i) - q i * aeval (coordinateBasePoint pθ pt) (h i)) ≤ δ)
    (hδ : δ < v (jacobianSchurComplement xi pθ pt pν γ Γ g h a b q).det ^ 2) :
    ∃ (y : F) (e : ι → F), aeval (scaledPoint pt pν y e) Γ = 0 ∧
      (∀ i, aeval (scaledPoint pt pν y e) (g i) * ∏ l, (1 + e (xi l)) ^ a i l =
        q i * (aeval (scaledPoint pt pν y e) (h i) * ∏ l, (1 + e (xi l)) ^ b i l)) ∧
      v (y - pθ) * v (jacobianSchurComplement xi pθ pt pν γ Γ g h a b q).det ≤ δ ∧
      ∀ j, v (e j) * v (jacobianSchurComplement xi pθ pt pν γ Γ g h a b q).det ≤ δ := by
  classical
  have hγ0 : γ ≠ 0 := by intro h; rw [h, map_zero] at hγ1; exact zero_ne_one hγ1
  have hS : ∀ o, scalingSubst (F := F) pt pν o ∈ integralPolynomials v (Unit ⊕ ι) := by
    intro o; rcases o with u | j
    · exact X_mem_integralPolynomials v _
    · exact add_mem (C_mem_integralPolynomials_of_le_one v (hpt j)) (mul_mem (C_mem_integralPolynomials_of_le_one v (hpν j)) (X_mem_integralPolynomials v _))
  have hmf : ∀ c : Fin r → ℕ, monomialFactor (F := F) xi c ∈ integralPolynomials v (Unit ⊕ ι) := fun c =>
    prod_mem fun l _ => pow_mem (add_mem (one_mem _) (X_mem_integralPolynomials v _)) _
  have hint : ∀ o, monomialEquations xi pt pν γ Γ g h a b q o ∈ integralPolynomials v (Unit ⊕ ι) := by
    intro o; rcases o with u | i
    · exact mul_mem (C_mem_integralPolynomials_of_le_one v (by rw [map_inv₀, hγ1, inv_one])) (aeval_mem_integralPolynomials v hv _ hS _)
    · exact sub_mem (mul_mem (aeval_mem_integralPolynomials v hv _ hS _) (hmf _))
        (mul_mem (C_mem_integralPolynomials_of_le_one v (hq i)) (mul_mem (aeval_mem_integralPolynomials v hv _ hS _) (hmf _)))
  have hm : ∀ c : Fin r → ℕ, eval (unknownsBasePoint pθ) (monomialFactor (F := F) xi c) = 1 := fun c => by simp [eval_monomialFactor, unknownsBasePoint]
  obtain ⟨Y, hY, hYd⟩ := exists_eval_eq_zero_near_of_fintype v hH (monomialEquations xi pt pν γ Γ g h a b q) (unknownsBasePoint pθ) δ
    (fun i => (mem_integralPolynomials_iff v).1 (hint i)) (fun j => by rcases j with u | j <;> simp [unknownsBasePoint, hθ])
    (fun i => by
      rcases i with u | i
      · simp only [monomialEquations, map_mul, eval_C, eval_unknownsBasePoint_aeval_scalingSubst, h0, mul_zero, map_zero]; exact zero_le
      · simp only [monomialEquations, map_sub, map_mul, eval_C, eval_unknownsBasePoint_aeval_scalingSubst, hm, mul_one]; exact hi i)
    (by rwa [det_pderiv_monomialEquations_eq_det_schurComplement xi pθ pt pν γ Γ g h a b q hγ hγ0])
  rw [det_pderiv_monomialEquations_eq_det_schurComplement xi pθ pt pν γ Γ g h a b q hγ hγ0] at hYd
  have hev : ∀ p : MvPolynomial (Unit ⊕ ι) k, eval Y (aeval (scalingSubst pt pν) p) =
      aeval (scaledPoint pt pν (Y (.inl ())) fun j => Y (.inr j)) p := fun p => eval_aeval_scalingSubst pt pν Y p
  refine ⟨Y (.inl ()), fun j => Y (.inr j), ?_, fun i => ?_, ?_, fun j => ?_⟩
  · have := hY (.inl ()); simp only [monomialEquations, map_mul, eval_C, hev] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hγ0)
  · have := hY (.inr i); simp only [monomialEquations, map_sub, map_mul, eval_C, hev, eval_monomialFactor] at this
    exact sub_eq_zero.1 this
  · simpa [unknownsBasePoint] using hYd (.inl ())
  · simpa [unknownsBasePoint] using hYd (.inr j)

end Desingularization.SemistableReduction.FormalFlows.BallLemma
