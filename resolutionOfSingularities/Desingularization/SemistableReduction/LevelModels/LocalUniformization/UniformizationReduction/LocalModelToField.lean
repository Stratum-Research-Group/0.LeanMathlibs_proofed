import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.SemistableLocalModel
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalModelDimZero

section
variable {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0) (π : vC.integer)
  {r : ℕ} (x : Fin r → L)

noncomputable def coordsWithComplement : Fin (r + 1) → L := Fin.cons (algebraMap C L (π : C) / ∏ i, x i) x

noncomputable def mvPolynomialToField : MvPolynomial (Fin (r + 1)) vC.integer →ₐ[vC.integer] L :=
  MvPolynomial.aeval (coordsWithComplement vC π x)

theorem mvPolynomialToField_localModelRelation (hx : ∏ i, x i ≠ 0) : mvPolynomialToField vC π x (localModelRelation vC.integer r π) = 0 := by
  have h1 : mvPolynomialToField vC π x (localModelRelation vC.integer r π) = ∏ i, coordsWithComplement vC π x i - algebraMap C L (π : C) := by
    unfold mvPolynomialToField localModelRelation
    rw [map_sub, map_prod, MvPolynomial.aeval_C]
    simp only [MvPolynomial.aeval_X]
    rfl
  rw [h1, Fin.prod_univ_succ]
  simp only [coordsWithComplement, Fin.cons_zero, Fin.cons_succ]
  rw [div_mul_cancel₀ _ hx, sub_self]

theorem mvPolynomialToField_eq_zero_of_mem_span (hx : ∏ i, x i ≠ 0) :
    ∀ a ∈ Ideal.span {localModelRelation vC.integer r π}, mvPolynomialToField vC π x a = 0 := by
  intro a ha
  have h : Ideal.span {localModelRelation vC.integer r π} ≤ RingHom.ker (mvPolynomialToField vC π x) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact mvPolynomialToField_localModelRelation vC π x hx
  exact h ha

noncomputable def localModelToField (hx : ∏ i, x i ≠ 0) : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing vC.integer r π →ₐ[vC.integer] L :=
  Ideal.Quotient.liftₐ _ (mvPolynomialToField vC π x) (mvPolynomialToField_eq_zero_of_mem_span vC π x hx)

theorem localModelToField_mk (hx : ∏ i, x i ≠ 0) (F : MvPolynomial (Fin (r + 1)) vC.integer) :
    localModelToField vC π x hx (Ideal.Quotient.mk _ F) = mvPolynomialToField vC π x F := rfl

end

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalModelDimZero
