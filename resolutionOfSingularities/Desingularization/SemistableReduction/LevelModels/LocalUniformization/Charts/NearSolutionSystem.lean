import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.IntegralPolynomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {F : Type u} [Field F] [Algebra k F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def coordinateSubst (pt pν : ι → F) : Unit ⊕ ι → MvPolynomial (Unit ⊕ ι) F
  | .inl u => X (.inl u)
  | .inr j => C (pt j) + C (pν j) * X (.inr j)

def basePoint (pθ : F) (pt : ι → F) : Unit ⊕ ι → F := Sum.elim (fun _ => pθ) pt

def perturbedPoint (pt pν : ι → F) (y : F) (e : ι → F) : Unit ⊕ ι → F := Sum.elim (fun _ => y) fun j => pt j + pν j * e j

noncomputable def monomialFactor {r : ℕ} (xi : Fin r → ι) (a : Fin r → ℕ) : MvPolynomial (Unit ⊕ ι) F :=
  ∏ l, (1 + X (.inr (xi l))) ^ a l

def monomialFactorDeriv {r : ℕ} (xi : Fin r → ι) (a : Fin r → ℕ) (j : ι) : F := ∑ l, if xi l = j then (a l : F) else 0

theorem eval_aeval_coordinateSubst (pt pν : ι → F) (y : Unit ⊕ ι → F) (p : MvPolynomial (Unit ⊕ ι) k) :
    eval y (aeval (coordinateSubst pt pν) p) = aeval (perturbedPoint pt pν (y (.inl ())) fun j => y (.inr j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    simp only [map_mul, aeval_X, h]
    congr 1
    rcases n with u | j <;> simp [coordinateSubst, perturbedPoint]

theorem pderiv_aeval_coordinateSubst (pt pν : ι → F) (o : Unit ⊕ ι) (p : MvPolynomial (Unit ⊕ ι) k) :
    pderiv o (aeval (coordinateSubst pt pν) p) =
      ∑ o', aeval (coordinateSubst pt pν) (pderiv o' p) * pderiv o (coordinateSubst pt pν o') := by
  have := derivation_aeval_eq_sum_pderiv ((pderiv o : Derivation F (MvPolynomial (Unit ⊕ ι) F) _).restrictScalars k)
    (coordinateSubst pt pν) p
  simpa using this

def basePointUnknowns (pθ : F) : Unit ⊕ ι → F := Sum.elim (fun _ => pθ) 0

def columnScale (pν : ι → F) : Unit ⊕ ι → F := Sum.elim (fun _ => 1) pν

theorem eval_pderiv_coordinateSubst (pt pν : ι → F) (y : Unit ⊕ ι → F) (o o' : Unit ⊕ ι) :
    eval y (pderiv o (coordinateSubst pt pν o')) = if o' = o then columnScale pν o else 0 := by
  rcases o with u | j <;> rcases o' with u' | j' <;> simp [coordinateSubst, columnScale, pderiv_X, Pi.single_apply]
  split_ifs with h <;> simp [h]

theorem eval_basePointUnknowns_aeval_coordinateSubst (pθ : F) (pt pν : ι → F) (p : MvPolynomial (Unit ⊕ ι) k) :
    eval (basePointUnknowns pθ) (aeval (coordinateSubst pt pν) p) = aeval (basePoint pθ pt) p := by
  rw [eval_aeval_coordinateSubst]; congr 1; ext o; rcases o with u | j <;> simp [perturbedPoint, basePoint, basePointUnknowns]

theorem eval_basePointUnknowns_pderiv_aeval_coordinateSubst (pθ : F) (pt pν : ι → F) (o : Unit ⊕ ι) (p : MvPolynomial (Unit ⊕ ι) k) :
    eval (basePointUnknowns pθ) (pderiv o (aeval (coordinateSubst pt pν) p)) = aeval (basePoint pθ pt) (pderiv o p) * columnScale pν o := by
  rw [pderiv_aeval_coordinateSubst, map_sum]
  simp only [map_mul, eval_basePointUnknowns_aeval_coordinateSubst, eval_pderiv_coordinateSubst, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem eval_monomialFactor {r : ℕ} (xi : Fin r → ι) (a : Fin r → ℕ) (y : Unit ⊕ ι → F) :
    eval y (monomialFactor xi a) = ∏ l, (1 + y (.inr (xi l))) ^ a l := by
  simp [monomialFactor]

theorem eval_basePointUnknowns_pderiv_monomialFactor {r : ℕ} (xi : Fin r → ι) (a : Fin r → ℕ) (pθ : F) (o : Unit ⊕ ι) :
    eval (basePointUnknowns pθ) (pderiv o (monomialFactor (F := F) xi a)) = Sum.elim (fun _ => 0) (monomialFactorDeriv xi a) o := by
  classical
  have key : ∀ s : Finset (Fin r), eval (basePointUnknowns pθ) (∏ l ∈ s, (1 + X (.inr (xi l)) : MvPolynomial (Unit ⊕ ι) F) ^ a l)
      = 1 ∧ eval (basePointUnknowns pθ) (pderiv o (∏ l ∈ s, (1 + X (.inr (xi l)) : MvPolynomial (Unit ⊕ ι) F) ^ a l)) =
        ∑ l ∈ s, if Sum.inr (xi l) = o then (a l : F) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, Derivation.leibniz, Derivation.leibniz_pow]
      have h1 : eval (basePointUnknowns pθ) (1 + X (.inr (xi b)) : MvPolynomial (Unit ⊕ ι) F) = 1 := by simp [basePointUnknowns]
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
  | .inl _ => C γ⁻¹ * aeval (coordinateSubst pt pν) Γ
  | .inr i => aeval (coordinateSubst pt pν) (g i) * monomialFactor xi (a i) - C (q i) * aeval (coordinateSubst pt pν) (h i)

noncomputable def jacobianSchurComplement {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F) (γ : F)
    (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a : ι → Fin r → ℕ)
    (q : ι → F) : Matrix ι ι F := Matrix.of fun i j =>
  (aeval (basePoint pθ pt) (pderiv (.inr j) (g i)) - q i * aeval (basePoint pθ pt) (pderiv (.inr j) (h i))) * pν j
    + aeval (basePoint pθ pt) (g i) * monomialFactorDeriv xi (a i) j
    - (aeval (basePoint pθ pt) (pderiv (.inl ()) (g i)) - q i * aeval (basePoint pθ pt) (pderiv (.inl ()) (h i))) *
      (γ⁻¹ * (aeval (basePoint pθ pt) (pderiv (.inr j) Γ) * pν j))

theorem det_jacobian_systemEquations {r : ℕ} (xi : Fin r → ι) (pθ : F) (pt pν : ι → F) (γ : F)
    (Γ : MvPolynomial (Unit ⊕ ι) k) (g h : ι → MvPolynomial (Unit ⊕ ι) k) (a : ι → Fin r → ℕ)
    (q : ι → F) (hγ : aeval (basePoint pθ pt) (pderiv (.inl ()) Γ) = γ) (hγ0 : γ ≠ 0) :
    Matrix.det (Matrix.of fun i j => eval (basePointUnknowns pθ) (pderiv j (systemEquations xi pt pν γ Γ g h a q i))) =
      (jacobianSchurComplement xi pθ pt pν γ Γ g h a q).det := by
  have hm : ∀ i, eval (basePointUnknowns pθ) (monomialFactor (F := F) xi (a i)) = 1 := fun i => by simp [eval_monomialFactor, basePointUnknowns]
  have e : (Matrix.of fun i j => eval (basePointUnknowns pθ) (pderiv j (systemEquations xi pt pν γ Γ g h a q i))) =
      Matrix.fromBlocks 1 (Matrix.of fun _ j => γ⁻¹ * (aeval (basePoint pθ pt) (pderiv (.inr j) Γ) * pν j))
        (Matrix.of fun i _ => aeval (basePoint pθ pt) (pderiv (.inl ()) (g i)) -
          q i * aeval (basePoint pθ pt) (pderiv (.inl ()) (h i)))
        (Matrix.of fun i j => (aeval (basePoint pθ pt) (pderiv (.inr j) (g i)) -
          q i * aeval (basePoint pθ pt) (pderiv (.inr j) (h i))) * pν j
          + aeval (basePoint pθ pt) (g i) * monomialFactorDeriv xi (a i) j) := by
    ext i j
    rcases i with u | i <;> rcases j with u' | j
    · simp [systemEquations, eval_basePointUnknowns_pderiv_aeval_coordinateSubst, columnScale, hγ, hγ0]
    · simp [systemEquations, eval_basePointUnknowns_pderiv_aeval_coordinateSubst, columnScale]
    · simp [systemEquations, Derivation.leibniz, eval_basePointUnknowns_pderiv_aeval_coordinateSubst, eval_basePointUnknowns_pderiv_monomialFactor, hm, columnScale]
    · simp only [systemEquations, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, map_sub, Derivation.leibniz, smul_eq_mul,
        map_add, map_mul, eval_basePointUnknowns_pderiv_aeval_coordinateSubst, eval_basePointUnknowns_pderiv_monomialFactor, eval_basePointUnknowns_aeval_coordinateSubst, hm, pderiv_C, eval_C, columnScale,
        Sum.elim_inr, map_zero, mul_zero]
      ring
  rw [e, Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [jacobianSchurComplement, Matrix.mul_apply]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems
