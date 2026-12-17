import Desingularization.SemistableReduction.ChartsOfValuations.NewtonHenselIntegralPolynomials
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.Charts.IntegralPolynomials

variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def scalingSubst (pt pν : ι → F) : Unit ⊕ ι → MvPolynomial (Unit ⊕ ι) F
  | .inl u => X (.inl u)
  | .inr j => C (pt j) + C (pν j) * X (.inr j)

def coordinateBasePoint (pθ : F) (pt : ι → F) : Unit ⊕ ι → F := Sum.elim (fun _ => pθ) pt

def scaledPoint (pt pν : ι → F) (y : F) (e : ι → F) : Unit ⊕ ι → F := Sum.elim (fun _ => y) fun j => pt j + pν j * e j

noncomputable def monomialFactor {r : ℕ} (xi : Fin r → ι) (a : Fin r → ℕ) : MvPolynomial (Unit ⊕ ι) F :=
  ∏ l, (1 + X (.inr (xi l))) ^ a l

def monomialFactorDeriv {r : ℕ} (xi : Fin r → ι) (a : Fin r → ℕ) (j : ι) : F := ∑ l, if xi l = j then (a l : F) else 0

theorem eval_aeval_scalingSubst (pt pν : ι → F) (y : Unit ⊕ ι → F) (p : MvPolynomial (Unit ⊕ ι) k) :
    eval y (aeval (scalingSubst pt pν) p) = aeval (scaledPoint pt pν (y (.inl ())) fun j => y (.inr j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    simp only [map_mul, aeval_X, h]
    congr 1
    rcases n with u | j <;> simp [scalingSubst, scaledPoint]

theorem pderiv_aeval_scalingSubst (pt pν : ι → F) (o : Unit ⊕ ι) (p : MvPolynomial (Unit ⊕ ι) k) :
    pderiv o (aeval (scalingSubst pt pν) p) =
      ∑ o', aeval (scalingSubst pt pν) (pderiv o' p) * pderiv o (scalingSubst pt pν o') := by
  have := derivation_aeval_eq_sum_pderiv ((pderiv o : Derivation F (MvPolynomial (Unit ⊕ ι) F) _).restrictScalars k)
    (scalingSubst pt pν) p
  simpa using this

def unknownsBasePoint (pθ : F) : Unit ⊕ ι → F := Sum.elim (fun _ => pθ) 0

def columnScale (pν : ι → F) : Unit ⊕ ι → F := Sum.elim (fun _ => 1) pν

theorem eval_pderiv_scalingSubst (pt pν : ι → F) (y : Unit ⊕ ι → F) (o o' : Unit ⊕ ι) :
    eval y (pderiv o (scalingSubst pt pν o')) = if o' = o then columnScale pν o else 0 := by
  rcases o with u | j <;> rcases o' with u' | j' <;> simp [scalingSubst, columnScale, pderiv_X, Pi.single_apply]
  split_ifs with h <;> simp [h]

theorem eval_unknownsBasePoint_aeval_scalingSubst (pθ : F) (pt pν : ι → F) (p : MvPolynomial (Unit ⊕ ι) k) :
    eval (unknownsBasePoint pθ) (aeval (scalingSubst pt pν) p) = aeval (coordinateBasePoint pθ pt) p := by
  rw [eval_aeval_scalingSubst]; congr 1; ext o; rcases o with u | j <;> simp [scaledPoint, coordinateBasePoint, unknownsBasePoint]

theorem eval_unknownsBasePoint_pderiv_aeval_scalingSubst (pθ : F) (pt pν : ι → F) (o : Unit ⊕ ι) (p : MvPolynomial (Unit ⊕ ι) k) :
    eval (unknownsBasePoint pθ) (pderiv o (aeval (scalingSubst pt pν) p)) = aeval (coordinateBasePoint pθ pt) (pderiv o p) * columnScale pν o := by
  rw [pderiv_aeval_scalingSubst, map_sum]
  simp only [map_mul, eval_unknownsBasePoint_aeval_scalingSubst, eval_pderiv_scalingSubst, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem eval_monomialFactor {r : ℕ} (xi : Fin r → ι) (a : Fin r → ℕ) (y : Unit ⊕ ι → F) :
    eval y (monomialFactor xi a) = ∏ l, (1 + y (.inr (xi l))) ^ a l := by
  simp [monomialFactor]

theorem eval_unknownsBasePoint_pderiv_monomialFactor {r : ℕ} (xi : Fin r → ι) (a : Fin r → ℕ) (pθ : F) (o : Unit ⊕ ι) :
    eval (unknownsBasePoint pθ) (pderiv o (monomialFactor (F := F) xi a)) = Sum.elim (fun _ => 0) (monomialFactorDeriv xi a) o := by
  classical
  have key : ∀ s : Finset (Fin r), eval (unknownsBasePoint pθ) (∏ l ∈ s, (1 + X (.inr (xi l)) : MvPolynomial (Unit ⊕ ι) F) ^ a l)
      = 1 ∧ eval (unknownsBasePoint pθ) (pderiv o (∏ l ∈ s, (1 + X (.inr (xi l)) : MvPolynomial (Unit ⊕ ι) F) ^ a l)) =
        ∑ l ∈ s, if Sum.inr (xi l) = o then (a l : F) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, Derivation.leibniz, Derivation.leibniz_pow]
      have h1 : eval (unknownsBasePoint pθ) (1 + X (.inr (xi b)) : MvPolynomial (Unit ⊕ ι) F) = 1 := by simp [unknownsBasePoint]
      simp only [map_mul, map_add, smul_eq_mul, nsmul_eq_mul, map_pow, map_natCast, h1, one_pow, ih.1, ih.2,
        mul_one, one_mul, Derivation.map_one_eq_zero, pderiv_X, zero_add, Pi.single_apply]
      refine ⟨trivial, ?_⟩
      split_ifs <;> simp [add_comm]
  rw [monomialFactor, (key Finset.univ).2]
  rcases o with u | j
  · simp
  · simp [monomialFactorDeriv]

noncomputable def systemEquations {r : ℕ} (xi : Fin r → ι) (pt pν : ι → F) (γ : F) (Γ : MvPolynomial (Unit ⊕ ι) k)
    (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a : ι → Fin r → ℕ) (q : ι → F) :
    Unit ⊕ ι → MvPolynomial (Unit ⊕ ι) F
  | .inl _ => C γ⁻¹ * aeval (scalingSubst pt pν) Γ
  | .inr i => aeval (scalingSubst pt pν) (g i) * monomialFactor xi (a i) - C (q i) * aeval (scalingSubst pt pν) (h i)

noncomputable def schurComplement {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F) (γ : F)
    (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a : ι → Fin r → ℕ)
    (q : ι → F) : Matrix ι ι F := Matrix.of fun i j =>
  (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) (g i)) - q i * aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) (h i))) * pν j
    + aeval (coordinateBasePoint pθ pt) (g i) * monomialFactorDeriv xi (a i) j
    - (aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) (g i)) - q i * aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) (h i))) *
      (γ⁻¹ * (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) Γ) * pν j))

theorem det_jacobian_eq_det_schurComplement {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F) (γ : F)
    (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a : ι → Fin r → ℕ)
    (q : ι → F) (hγ : aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) Γ) = γ) (hγ0 : γ ≠ 0) :
    Matrix.det (Matrix.of fun i j => eval (unknownsBasePoint pθ) (pderiv j (systemEquations xi pt pν γ Γ g h a q i))) =
      (schurComplement xi pθ pt pν γ Γ g h a q).det := by
  have hm : ∀ i, eval (unknownsBasePoint pθ) (monomialFactor (F := F) xi (a i)) = 1 := fun i => by simp [eval_monomialFactor, unknownsBasePoint]
  have e : (Matrix.of fun i j => eval (unknownsBasePoint pθ) (pderiv j (systemEquations xi pt pν γ Γ g h a q i))) =
      Matrix.fromBlocks 1 (Matrix.of fun _ j => γ⁻¹ * (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) Γ) * pν j))
        (Matrix.of fun i _ => aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) (g i)) -
          q i * aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) (h i)))
        (Matrix.of fun i j => (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) (g i)) -
          q i * aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) (h i))) * pν j
          + aeval (coordinateBasePoint pθ pt) (g i) * monomialFactorDeriv xi (a i) j) := by
    ext i j
    rcases i with u | i <;> rcases j with u' | j
    · simp [systemEquations, eval_unknownsBasePoint_pderiv_aeval_scalingSubst, columnScale, hγ, hγ0]
    · simp [systemEquations, eval_unknownsBasePoint_pderiv_aeval_scalingSubst, columnScale]
    · simp [systemEquations, Derivation.leibniz, eval_unknownsBasePoint_pderiv_aeval_scalingSubst, eval_unknownsBasePoint_pderiv_monomialFactor, hm, columnScale]
    · simp only [systemEquations, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, map_sub, Derivation.leibniz, smul_eq_mul,
        map_add, map_mul, eval_unknownsBasePoint_pderiv_aeval_scalingSubst, eval_unknownsBasePoint_pderiv_monomialFactor, eval_unknownsBasePoint_aeval_scalingSubst, hm, pderiv_C, eval_C, columnScale,
        Sum.elim_inr, map_zero, mul_zero]
      ring
  rw [e, Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [schurComplement, Matrix.mul_apply]

theorem exists_solution_of_lt_det_schurComplement_sq {v : Valuation F ℝ≥0} (hH : Desingularization.SemistableReduction.ImmediateExtensions.NewtonHenselSquareSystem k F v)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F)
    (γ : F) (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a : ι → Fin r → ℕ)
    (q : ι → F) (δ : ℝ≥0) (hθ : v pθ ≤ 1) (hpt : ∀ j, v (pt j) ≤ 1) (hpν : ∀ j, v (pν j) ≤ 1)
    (hq : ∀ i, v (q i) ≤ 1) (hγ : aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) Γ) = γ) (hγ1 : v γ = 1)
    (h0 : aeval (coordinateBasePoint pθ pt) Γ = 0)
    (hi : ∀ i, v (aeval (coordinateBasePoint pθ pt) (g i) - q i * aeval (coordinateBasePoint pθ pt) (h i)) ≤ δ)
    (hδ : δ < v (schurComplement xi pθ pt pν γ Γ g h a q).det ^ 2) :
    ∃ (y : F) (e : ι → F), aeval (scaledPoint pt pν y e) Γ = 0 ∧
      (∀ i, aeval (scaledPoint pt pν y e) (g i) * ∏ l, (1 + e (xi l)) ^ a i l = q i * aeval (scaledPoint pt pν y e) (h i)) ∧
      v (y - pθ) * v (schurComplement xi pθ pt pν γ Γ g h a q).det ≤ δ ∧
      ∀ j, v (e j) * v (schurComplement xi pθ pt pν γ Γ g h a q).det ≤ δ := by
  classical
  have hγ0 : γ ≠ 0 := by intro h; rw [h, map_zero] at hγ1; exact zero_ne_one hγ1
  have hS : ∀ o, scalingSubst (F := F) pt pν o ∈ integralPolynomials v (Unit ⊕ ι) := by
    intro o; rcases o with u | j
    · exact X_mem_integralPolynomials v _
    · exact add_mem (C_mem_integralPolynomials_of_le_one v (hpt j)) (mul_mem (C_mem_integralPolynomials_of_le_one v (hpν j)) (X_mem_integralPolynomials v _))
  have hmf : ∀ i, monomialFactor (F := F) xi (a i) ∈ integralPolynomials v (Unit ⊕ ι) := fun i =>
    prod_mem fun l _ => pow_mem (add_mem (one_mem _) (X_mem_integralPolynomials v _)) _
  have hint : ∀ o, systemEquations xi pt pν γ Γ g h a q o ∈ integralPolynomials v (Unit ⊕ ι) := by
    intro o; rcases o with u | i
    · exact mul_mem (C_mem_integralPolynomials_of_le_one v (by rw [map_inv₀, hγ1, inv_one])) (aeval_mem_integralPolynomials v hv _ hS _)
    · exact sub_mem (mul_mem (aeval_mem_integralPolynomials v hv _ hS _) (hmf i))
        (mul_mem (C_mem_integralPolynomials_of_le_one v (hq i)) (aeval_mem_integralPolynomials v hv _ hS _))
  have hm : ∀ i, eval (unknownsBasePoint pθ) (monomialFactor (F := F) xi (a i)) = 1 := fun i => by simp [eval_monomialFactor, unknownsBasePoint]
  obtain ⟨Y, hY, hYd⟩ := exists_eval_eq_zero_near_of_fintype v hH (systemEquations xi pt pν γ Γ g h a q) (unknownsBasePoint pθ) δ
    (fun i => (mem_integralPolynomials_iff v).1 (hint i)) (fun j => by rcases j with u | j <;> simp [unknownsBasePoint, hθ])
    (fun i => by
      rcases i with u | i
      · simp only [systemEquations, map_mul, eval_C, eval_unknownsBasePoint_aeval_scalingSubst, h0, mul_zero, map_zero]; exact zero_le
      · simp only [systemEquations, map_sub, map_mul, eval_C, eval_unknownsBasePoint_aeval_scalingSubst, hm, mul_one]; exact hi i)
    (by rwa [det_jacobian_eq_det_schurComplement xi pθ pt pν γ Γ g h a q hγ hγ0])
  rw [det_jacobian_eq_det_schurComplement xi pθ pt pν γ Γ g h a q hγ hγ0] at hYd
  have hev : ∀ p : MvPolynomial (Unit ⊕ ι) k, eval Y (aeval (scalingSubst pt pν) p) =
      aeval (scaledPoint pt pν (Y (.inl ())) fun j => Y (.inr j)) p := fun p => eval_aeval_scalingSubst pt pν Y p
  refine ⟨Y (.inl ()), fun j => Y (.inr j), ?_, fun i => ?_, ?_, fun j => ?_⟩
  · have := hY (.inl ()); simp only [systemEquations, map_mul, eval_C, hev] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hγ0)
  · have := hY (.inr i); simp only [systemEquations, map_sub, map_mul, eval_C, hev, eval_monomialFactor] at this
    exact sub_eq_zero.1 this
  · simpa [unknownsBasePoint] using hYd (.inl ())
  · simpa [unknownsBasePoint] using hYd (.inr j)

end Desingularization.SemistableReduction.Charts.IntegralPolynomials
