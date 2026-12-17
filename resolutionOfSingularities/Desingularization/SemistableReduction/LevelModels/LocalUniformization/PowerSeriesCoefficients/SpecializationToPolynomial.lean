import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeparatingResidueBasis
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
open MvPolynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {d : ℕ}

noncomputable def specializationToPolynomial (w : Fin d → κ) : MvPolynomial (Option (Fin d)) k →ₐ[k] Polynomial κ :=
  aeval fun o => Option.elim o Polynomial.X (fun i => Polynomial.C (w i))

theorem specializationToPolynomial_pderiv (w : Fin d → κ) (q : MvPolynomial (Option (Fin d)) k) :
    specializationToPolynomial w (pderiv none q) = Polynomial.derivative (specializationToPolynomial w q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [specializationToPolynomial]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, hp,
      Polynomial.derivative_mul]
    cases n with
    | none => simp [specializationToPolynomial]; ring
    | some i => simp [specializationToPolynomial, pderiv_X_of_ne (Option.some_ne_none i)]; ring

theorem aeval_specializationToPolynomial (w : Fin d → κ) (a : κ) (q : MvPolynomial (Option (Fin d)) k) :
    Polynomial.aeval a (specializationToPolynomial w q) = aeval (fun o => Option.elim o a w) q := by
  have := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := k)
    (fun o => Option.elim o Polynomial.X (fun i => Polynomial.C (w i)))
    ((Polynomial.aeval a).restrictScalars k))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
  rw [specializationToPolynomial, this]
  congr 2; funext o; cases o <;> simp

theorem specializationToPolynomial_rename_some (w : Fin d → κ) (h : MvPolynomial (Fin d) k) :
    specializationToPolynomial w (rename some h) = Polynomial.C (aeval w h) := by
  rw [specializationToPolynomial, aeval_rename]
  have h1 : ((fun o => Option.elim o Polynomial.X (fun i => Polynomial.C (w i))) ∘ some) =
      fun i => Polynomial.C (w i) := rfl
  have := congrArg (fun φ => φ h)
    (MvPolynomial.comp_aeval (R := k) w (IsScalarTower.toAlgHom k κ (Polynomial κ)))
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at this
  rw [h1, this]

theorem exists_mvPolynomial_root_pderiv_ne_zero_of_isSeparable (w : Fin d → κ) (a : κ)
    (ha : IsSeparable (IntermediateField.adjoin k (Set.range w)) a) :
    ∃ q : MvPolynomial (Option (Fin d)) k, aeval (fun o => Option.elim o a w) q = 0 ∧
      aeval (fun o => Option.elim o a w) (pderiv none q) ≠ 0 := by
  set F := IntermediateField.adjoin k (Set.range w)
  set g := minpoly F a
  obtain ⟨D, hD, hD0, hDg⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ResidueSeparability.exists_mul_coeff_mem_adjoin (k := k) (Set.range w) g
  set T : Polynomial κ := Polynomial.C D * g.map (algebraMap F κ) with hT
  have hTc : ∀ n, ∃ h : MvPolynomial (Fin d) k, aeval w h = T.coeff n := by
    intro n
    have : T.coeff n ∈ Algebra.adjoin k (Set.range w) := by
      rw [hT, Polynomial.coeff_C_mul, Polynomial.coeff_map]; exact hDg n
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨h, hh⟩ := this
    exact ⟨h, hh⟩
  choose h hh using hTc
  set q : MvPolynomial (Option (Fin d)) k :=
    ∑ n ∈ Finset.range (T.natDegree + 1), rename some (h n) * X none ^ n
  have hq : specializationToPolynomial w q = T := by
    simp only [q, map_sum, map_mul, map_pow, specializationToPolynomial_rename_some, hh]
    have hX : specializationToPolynomial w (X none : MvPolynomial (Option (Fin d)) k) = Polynomial.X := by
      simp [specializationToPolynomial]
    rw [hX]; exact (Polynomial.as_sum_range_C_mul_X_pow T).symm
  refine ⟨q, ?_, ?_⟩
  · rw [← aeval_specializationToPolynomial, hq, hT, map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap,
      minpoly.aeval, mul_zero]
  · rw [← aeval_specializationToPolynomial, specializationToPolynomial_pderiv, hq, hT, Polynomial.derivative_C_mul, map_mul,
      Polynomial.aeval_C, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
    exact mul_ne_zero (by simpa using hD0)
      (Polynomial.Separable.aeval_derivative_ne_zero ha (minpoly.aeval F a))

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
