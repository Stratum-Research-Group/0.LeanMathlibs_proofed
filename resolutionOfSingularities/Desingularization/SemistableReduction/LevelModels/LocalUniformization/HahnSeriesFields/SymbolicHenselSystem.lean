import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SymbolEvaluation
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

universe u
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] {n b : ℕ}

theorem exists_symbolic_henselSystem_solution [CompleteSpace F] (σB : Fin b → Fin n)
    (h : v.integer → (MvPolynomial (Fin n) v.integer →+* F) → F)
    (hh : ∀ c, IsHenselianFunctionWithResidue (extendedMaximalIdeal v v.integer n) (h c) (C c)) (p : HenselSystem (MvPolynomial (Fin b) v.integer) (extendedMaximalIdeal v v.integer b)) :
    ∃ (G : Fin p.m → MvPolynomial (Fin p.m) (MvPolynomial (Fin b) (MvPolynomial v.integer ℤ)))
      (y : (MvPolynomial (Fin n) v.integer →+* F) → Fin p.m → F),
      (∀ i, map (map (evalSymbols v.integer)) (G i) = p.G i) ∧
      (∀ l, IsHenselianFunctionWithResidue (extendedMaximalIdeal v v.integer n) (fun π => y π l) (rename σB (p.y₀ l))) ∧
      ∀ π, IsAdmissiblePoint (extendedMaximalIdeal v v.integer n) π → ∀ i, eval₂ (symbolEval σB h π) (y π) (G i) = 0 := by
  have hs := MvPolynomial.map_surjective (σ := Fin p.m) _ (MvPolynomial.map_surjective (σ := Fin b) _
    (evalSymbols_surjective (R := v.integer)))
  choose G hG using fun i => hs (p.G i)
  have hG0 : ∀ i, eval₂ ((Ideal.Quotient.mk (extendedMaximalIdeal v v.integer n)).comp (symbolResidue σB))
      (fun l => Ideal.Quotient.mk _ (rename σB (p.y₀ l))) (G i) = 0 := by
    intro i
    rw [eval₂_symbolResidue_mk_rename, hG i]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (rename_mem_extendedMaximalIdeal σB _ (p.hG i))
  have hU : IsUnit (Matrix.of fun i j => eval₂ ((Ideal.Quotient.mk (extendedMaximalIdeal v v.integer n)).comp
      (symbolResidue σB)) (fun l => Ideal.Quotient.mk _ (rename σB (p.y₀ l))) (pderiv j (G i))).det := by
    have e : (Matrix.of fun i j => eval₂ ((Ideal.Quotient.mk (extendedMaximalIdeal v v.integer n)).comp (symbolResidue σB))
        (fun l => Ideal.Quotient.mk _ (rename σB (p.y₀ l))) (pderiv j (G i))) =
        ((Ideal.Quotient.mk (extendedMaximalIdeal v v.integer n)).comp
          (rename σB : MvPolynomial (Fin b) v.integer →ₐ[v.integer] _).toRingHom).mapMatrix
          (jacobian p.G p.y₀) := by
      ext i j
      rw [Matrix.of_apply, eval₂_symbolResidue_mk_rename, ← pderiv_map, hG i]
      rfl
    rw [e, ← RingHom.map_det]
    obtain ⟨u, hu⟩ := p.hJ
    have h0 : ((Ideal.Quotient.mk (extendedMaximalIdeal v v.integer n)).comp
        (rename σB : MvPolynomial (Fin b) v.integer →ₐ[v.integer] _).toRingHom)
        (u * (jacobian p.G p.y₀).det - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (rename_mem_extendedMaximalIdeal σB _ hu)
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h0
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h0)
  obtain ⟨y, hy1, hy2⟩ := henselianFunctionHensel (A := MvPolynomial (Fin n) v.integer) (F := F)
    (I := extendedMaximalIdeal v v.integer n) _ (symbolEval σB h) ((Ideal.Quotient.mk _).comp (symbolResidue σB))
    (isHenselianFunctionWithResidue_symbolEval _ σB h hh) p.m G (fun l => rename σB (p.y₀ l)) hG0 hU
  exact ⟨G, y, hG, hy1, hy2⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition
