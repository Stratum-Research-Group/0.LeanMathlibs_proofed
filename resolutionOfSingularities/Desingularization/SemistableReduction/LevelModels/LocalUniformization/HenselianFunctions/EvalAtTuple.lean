import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def evalAtTuple (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {N : ℕ} (a : Fin N → Ω) : MvPolynomial (Fin N) R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
  { eval₂Hom (R.val : R →+* Ω) a with
    commutes' := fun c => by simp [MvPolynomial.algebraMap_apply] }

noncomputable def evalThroughPoint {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {N : ℕ} (P : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (v : Fin N → Ω) :
    MvPolynomial (Fin N) R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
  { eval₂Hom (P : R →+* Ω) v with
    commutes' := fun c => by simp [MvPolynomial.algebraMap_apply] }

theorem evalAtTuple_apply (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {N : ℕ} (a : Fin N → Ω) (Q : MvPolynomial (Fin N) R) :
    evalAtTuple R a Q = eval₂ (R.val : R →+* Ω) a Q := rfl

theorem evalThroughPoint_apply {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {N : ℕ} (P : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (v : Fin N → Ω) (Q : MvPolynomial (Fin N) R) :
    evalThroughPoint P v Q = eval₂ (P : R →+* Ω) v Q := rfl

theorem evalAtTuple_mem_sup_adjoin (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {N : ℕ} (a : Fin N → Ω) (Q : MvPolynomial (Fin N) R) :
    evalAtTuple R a Q ∈ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) := by
  rw [evalAtTuple_apply, MvPolynomial.eval₂_eq']
  have h1 : R ≤ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) := le_sup_left
  have h2 : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤
      R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) := le_sup_right
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ (h1 (Q.coeff d).2)
    (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (h2 (Algebra.subset_adjoin ⟨i, rfl⟩)) _)

variable {L : IntermediateField k Ω}

theorem evalAtTuple_injective_of_isGaussTuple (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRL : ∀ f ∈ R, f ∈ L) {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) : Function.Injective (evalAtTuple R a) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  ext d
  have h := nnnorm_coeff_le_nnnorm_eval₂_of_isGaussTuple R hRL hG Q d
  rw [← evalAtTuple_apply, hQ, nnnorm_zero, nonpos_iff_eq_zero, nnnorm_eq_zero] at h
  rw [MvPolynomial.coeff_zero_apply]; exact_mod_cast h

theorem sup_adjoin_le_range_evalAtTuple (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {N : ℕ} (a : Fin N → Ω) :
    R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ (evalAtTuple R a).range := by
  intro g hg
  obtain ⟨Q, rfl⟩ := exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin R a hg
  exact ⟨Q, rfl⟩

noncomputable def pointOnAdjoin (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRL : ∀ f ∈ R, f ∈ L) {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (P : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (v : Fin N → Ω) :
    (R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
  (evalThroughPoint P v).comp ((AlgEquiv.ofInjective (evalAtTuple R a) (evalAtTuple_injective_of_isGaussTuple R hRL hG)).symm.toAlgHom.comp
    (Subalgebra.inclusion (sup_adjoin_le_range_evalAtTuple R a)))

theorem pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRL : ∀ f ∈ R, f ∈ L) {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (P : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (v : Fin N → Ω)
    (g : (R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)) (Q : MvPolynomial (Fin N) R)
    (hg : (g : Ω) = evalAtTuple R a Q) : pointOnAdjoin R hRL hG P v g = eval₂ (P : R →+* Ω) v Q := by
  have e : Subalgebra.inclusion (sup_adjoin_le_range_evalAtTuple R a) g = AlgEquiv.ofInjective (evalAtTuple R a) (evalAtTuple_injective_of_isGaussTuple R hRL hG) Q :=
    Subtype.ext hg
  simp only [pointOnAdjoin, AlgHom.comp_apply, e]
  exact congrArg (evalThroughPoint P v) (AlgEquiv.symm_apply_apply _ Q)

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
