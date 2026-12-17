import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvaluationToField
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem exists_laurentSubalgebra_lift (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') (hπ : (πB : K) ≠ 0)
    (hv : AlgebraicIndependent K v) {C : Type u} [Field C] (φA : A →+* C) (w : Fin l → C)
    (hπ0 : φA πB ≠ 0) (hw0 : ∀ i, w i ≠ 0) :
    ∃ e : laurentSubalgebra A πB v →+* C, (∀ a : A, e (evalToLaurentSubalgebra A πB v (MvPolynomial.C a)) = φA a) ∧
      ∀ i, e (evalToLaurentSubalgebra A πB v (MvPolynomial.X i)) = w i := by
  letI := (evalToLaurentSubalgebra A πB v).toAlgebra
  haveI := isLocalization_laurentSubalgebra A πB v hπ hv
  have hU : ∀ y : Submonoid.powers (constMulProdX A πB l),
      IsUnit (MvPolynomial.eval₂Hom φA w (y : MvPolynomial (Fin l) A)) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]; apply IsUnit.pow
    rw [isUnit_iff_ne_zero]
    simp only [constMulProdX, map_mul, map_prod, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    exact mul_ne_zero hπ0 (Finset.prod_ne_zero_iff.mpr fun i _ => hw0 i)
  refine ⟨IsLocalization.lift (M := Submonoid.powers (constMulProdX A πB l)) (S := laurentSubalgebra A πB v) hU,
    fun a => ?_, fun i => ?_⟩
  · exact (IsLocalization.lift_eq (M := Submonoid.powers (constMulProdX A πB l)) (S := laurentSubalgebra A πB v) hU
      (MvPolynomial.C a)).trans (MvPolynomial.eval₂Hom_C _ _ _)
  · exact (IsLocalization.lift_eq (M := Submonoid.powers (constMulProdX A πB l)) (S := laurentSubalgebra A πB v) hU
      (MvPolynomial.X i)).trans (MvPolynomial.eval₂Hom_X' _ _ _)

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation
