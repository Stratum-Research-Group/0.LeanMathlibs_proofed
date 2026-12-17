import Desingularization.SemistableReduction.EquivariantFamilies.SymbolEvaluation
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.LetterComposition
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.HenselianFunctions.IsHenselianFunction

universe u
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] {n b : ℕ}

theorem exists_lift_equations_henselian_root [CompleteSpace F] (σB : Fin b → Fin n)
    (h : v.integer → (MvPolynomial (Fin n) v.integer →+* F) → F)
    (hh : ∀ c, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (h c) (C c)) (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot (MvPolynomial (Fin b) v.integer) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer b)) :
    ∃ (G : Fin p.m → MvPolynomial (Fin p.m) (MvPolynomial (Fin b) (MvPolynomial v.integer ℤ)))
      (y : (MvPolynomial (Fin n) v.integer →+* F) → Fin p.m → F),
      (∀ i, map (map (symbolEval v.integer)) (G i) = p.G i) ∧
      (∀ l, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (fun π => y π l) (rename σB (p.y₀ l))) ∧
      ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) π → ∀ i, eval₂ (evalSymbols σB h π) (y π) (G i) = 0 := by
  have hs := MvPolynomial.map_surjective (σ := Fin p.m) _ (MvPolynomial.map_surjective (σ := Fin b) _
    (symbolEval_surjective (R := v.integer)))
  choose G hG using fun i => hs (p.G i)
  have hG0 : ∀ i, eval₂ ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)).comp (symbolResidueHom σB))
      (fun l => Ideal.Quotient.mk _ (rename σB (p.y₀ l))) (G i) = 0 := by
    intro i
    rw [eval₂_symbolResidueHom_mk_rename, hG i]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (rename_mem_maximalIdealMvPolynomial σB _ (p.hG i))
  have hU : IsUnit (Matrix.of fun i j => eval₂ ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)).comp
      (symbolResidueHom σB)) (fun l => Ideal.Quotient.mk _ (rename σB (p.y₀ l))) (pderiv j (G i))).det := by
    have e : (Matrix.of fun i j => eval₂ ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)).comp (symbolResidueHom σB))
        (fun l => Ideal.Quotient.mk _ (rename σB (p.y₀ l))) (pderiv j (G i))) =
        ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)).comp
          (rename σB : MvPolynomial (Fin b) v.integer →ₐ[v.integer] _).toRingHom).mapMatrix
          (Desingularization.HenselianFunctions.jacobian p.G p.y₀) := by
      ext i j
      rw [Matrix.of_apply, eval₂_symbolResidueHom_mk_rename, ← pderiv_map, hG i]
      rfl
    rw [e, ← RingHom.map_det]
    obtain ⟨u, hu⟩ := p.hJ
    have h0 : ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)).comp
        (rename σB : MvPolynomial (Fin b) v.integer →ₐ[v.integer] _).toRingHom)
        (u * (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (rename_mem_maximalIdealMvPolynomial σB _ hu)
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h0
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h0)
  obtain ⟨y, hy1, hy2⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.henselianFunctionHensel_of_completeSpace (A := MvPolynomial (Fin n) v.integer) (F := F)
    (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) _ (evalSymbols σB h) ((Ideal.Quotient.mk _).comp (symbolResidueHom σB))
    (isHenselianFunctionWithResidue_evalSymbols _ σB h hh) p.m G (fun l => rename σB (p.y₀ l)) hG0 hU
  exact ⟨G, y, hG, hy1, hy2⟩

end Desingularization.SemistableReduction.EquivariantActions.LetterComposition
