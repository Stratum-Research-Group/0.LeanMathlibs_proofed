import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExponentialEquiv
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

section
variable {p : ℕ} [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] {L : ℕ → Submodule κ A} {K : ℕ}

lemma expEquiv_isPolynomial : ∃ P : MvPolynomial (indexSet L K) A, ∀ t, elementaryMatrices p L K t = eval (fun i => algebraMap κ A (t i)) P := by
  refine ⟨∏ i, ∑ n ∈ Finset.range p, C ((((n.factorial : κ))⁻¹) • elementaryMatrix L K i ^ n) * X i ^ n, fun t => ?_⟩
  simp only [elementaryMatrices, expTruncated, map_prod, map_sum, map_mul, eval_C, map_pow, eval_X]
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  rw [smul_pow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_pow]; ring

lemma eval_map {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (φ : B →ₗ[κ] κ)
    (P : MvPolynomial ι B) (t : ι → κ) :
    eval t (∑ u ∈ P.support, MvPolynomial.monomial u (φ (P.coeff u))) =
      φ (eval (fun i => algebraMap κ B (t i)) P) := by
  rw [map_sum, eval_eq (f := P), map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_monomial, Finsupp.prod]
  simp_rw [← map_pow (algebraMap κ B)]
  rw [← map_prod (algebraMap κ B) (fun i => t i ^ u i), mul_comm (coeff u P),
    ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
