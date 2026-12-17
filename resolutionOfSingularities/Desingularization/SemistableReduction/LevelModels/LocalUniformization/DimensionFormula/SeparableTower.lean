import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleResidueSeparable
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ResidueSeparability
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Polynomial

theorem aeval_aeval_option_elim_X_C {k F κ : Type*} [Field k] [Field F] [Field κ] [Algebra k F] [Algebra k κ]
    [Algebra F κ] [IsScalarTower k F κ] {d : ℕ} (w1 : Fin d → F) (w : Fin d → κ)
    (hw : ∀ i, algebraMap F κ (w1 i) = w i) (x : κ) (P : MvPolynomial (Option (Fin d)) k) :
    Polynomial.aeval x (MvPolynomial.aeval (fun o => Option.elim o (X : F[X]) fun i => C (w1 i)) P) =
      MvPolynomial.aeval (fun o => Option.elim o x w) P := by
  let φ : F[X] →ₐ[k] κ := (Polynomial.aeval x).restrictScalars k
  change φ _ = _
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun o => ?_)
  cases o with
  | none => simp [φ]
  | some i => simp [φ, hw]

theorem aeval_C_eq_C_aeval {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {d : ℕ} (w : Fin d → κ)
    (q : MvPolynomial (Fin d) k) :
    MvPolynomial.aeval (fun i => (C (w i) : κ[X])) q = C (MvPolynomial.aeval w q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem exists_separable_mvPolynomial_of_tower {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {d : ℕ} (w : Fin d → κ) (S : Set κ)
    (h1 : ∀ x ∈ S, ∃ P : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o x w) P = 0 ∧
      MvPolynomial.aeval (fun o => Option.elim o x w) (MvPolynomial.pderiv none P) ≠ 0)
    (h2 : ∀ T : Subfield κ, S ⊆ T → ∀ z : κ, ∃ ν : κ[X], (∀ i, ν.coeff i ∈ T) ∧ ν.eval z = 0 ∧
      ν.derivative.eval z ≠ 0)
    (z : κ) : ∃ P : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o z w) P = 0 ∧
      MvPolynomial.aeval (fun o => Option.elim o z w) (MvPolynomial.pderiv none P) ≠ 0 := by
  classical
  let F1 : IntermediateField k κ := (Subfield.closure (Set.range (MvPolynomial.aeval (R := k) w))).toIntermediateField
    (fun c => Subfield.subset_closure ⟨MvPolynomial.C c, by simp⟩)
  have hwF : ∀ i, w i ∈ F1 := fun i => Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
  let w1 : Fin d → F1 := fun i => ⟨w i, hwF i⟩
  have hS : ∀ x ∈ S, IsSeparable F1 x := by
    intro x hx
    obtain ⟨P, hP, hP'⟩ := h1 x hx
    refine isSeparable_of_aeval_derivative_ne_zero
      (MvPolynomial.aeval (fun o => Option.elim o (X : F1[X]) fun i => C (w1 i)) P) ?_ ?_
    · rw [aeval_aeval_option_elim_X_C w1 w (fun i => rfl) x P]; exact hP
    · rw [derivative_aeval_option_elim, aeval_aeval_option_elim_X_C w1 w (fun i => rfl) x]; exact hP'
  let E : IntermediateField F1 κ := IntermediateField.adjoin F1 S
  have : Algebra.IsSeparable F1 E := (IntermediateField.isSeparable_adjoin_iff_isSeparable F1 κ).2 hS
  have : Algebra.IsSeparable E κ := by
    constructor
    intro x
    obtain ⟨ν, hν, h0, h0'⟩ := h2 E.toSubfield (IntermediateField.subset_adjoin F1 S) x
    have hl : ν ∈ Polynomial.lifts (algebraMap E κ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨ν.coeff n, hν n⟩, rfl⟩
    obtain ⟨ν', hν'⟩ := (Polynomial.mem_lifts ν).1 hl
    refine isSeparable_of_aeval_derivative_ne_zero ν' ?_ ?_
    · rw [aeval_def, ← eval_map, hν']; exact h0
    · rw [aeval_def, ← eval_map, ← derivative_map, hν']; exact h0'
  have : Algebra.IsSeparable F1 κ := Algebra.IsSeparable.trans F1 E κ
  have hz : (minpoly F1 z).Separable := Algebra.IsSeparable.isSeparable F1 z
  set ν := (minpoly F1 z).map (algebraMap F1 κ) with hνdef
  have hν0 : ν.eval z = 0 := by rw [hνdef, eval_map, ← aeval_def, minpoly.aeval]
  have hν0' : ν.derivative.eval z ≠ 0 := by
    rw [hνdef, derivative_map, eval_map, ← aeval_def]
    exact hz.aeval_derivative_ne_zero (minpoly.aeval F1 z)
  have hνc : ∀ i, ν.coeff i ∈ Subfield.closure
      (((MvPolynomial.aeval (R := k) w).toRingHom.range : Subring κ) : Set κ) := by
    intro i
    rw [hνdef, coeff_map]
    have h := ((minpoly F1 z).coeff i).2
    have hset : (((MvPolynomial.aeval (R := k) w).toRingHom.range : Subring κ) : Set κ) =
        Set.range (MvPolynomial.aeval (R := k) w) := by ext x; simp
    rw [hset]; exact h
  obtain ⟨D, hD, hD0, hcoef⟩ := exists_common_denominator_coeff _ ν hνc
  have hQ : ∀ i, ∃ q : MvPolynomial (Fin d) k, MvPolynomial.aeval (R := k) w q = D * ν.coeff i := fun i => hcoef i
  choose Qc hQc using hQ
  let P : MvPolynomial (Option (Fin d)) k := ∑ i ∈ Finset.range (ν.natDegree + 1),
    MvPolynomial.rename some (Qc i) * MvPolynomial.X none ^ i
  have hr : ∀ q, MvPolynomial.aeval (fun o => Option.elim o (X : κ[X]) fun i => C (w i))
      (MvPolynomial.rename some q) = C (MvPolynomial.aeval (R := k) w q) := by
    intro q; rw [MvPolynomial.aeval_rename]; exact aeval_C_eq_C_aeval w q
  have hΨ : MvPolynomial.aeval (fun o => Option.elim o (X : κ[X]) fun i => C (w i)) P = C D * ν := by
    simp only [P, map_sum, map_mul, map_pow]
    conv_rhs => rw [ν.as_sum_range_C_mul_X_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr, hQc, MvPolynomial.aeval_X, C_mul, mul_assoc]
    rfl
  refine ⟨P, ?_, ?_⟩
  · rw [← aeval_aeval_option_elim_X_C (F := κ) w w (fun i => rfl) z P, hΨ, Polynomial.coe_aeval_eq_eval, eval_mul,
      eval_C, hν0, mul_zero]
  · rw [← aeval_aeval_option_elim_X_C (F := κ) w w (fun i => rfl) z, ← derivative_aeval_option_elim, hΨ, derivative_C_mul,
      Polynomial.coe_aeval_eq_eval, eval_mul, eval_C]
    exact mul_ne_zero hD0 hν0'

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ResidueSeparability
