import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.ExponentialProducts
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {p : ℕ} [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] {L : ℕ → Submodule κ A} {K : ℕ}

lemma exists_mvPolynomial_expProduct_eq_eval : ∃ P : MvPolynomial (BasisIndex L K) A, ∀ t, expProduct p L K t = eval (fun i => algebraMap κ A (t i)) P := by
  refine ⟨∏ i, ∑ n ∈ Finset.range p, C ((((n.factorial : κ))⁻¹) • levelBasisVector L K i ^ n) * X i ^ n, fun t => ?_⟩
  simp only [expProduct, truncatedExp, map_prod, map_sum, map_mul, eval_C, map_pow, eval_X]
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  rw [smul_pow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_pow]; ring

lemma eval_sum_monomial_apply_coeff {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (φ : B →ₗ[κ] κ)
    (P : MvPolynomial ι B) (t : ι → κ) :
    eval t (∑ u ∈ P.support, monomial u (φ (P.coeff u))) =
      φ (eval (fun i => algebraMap κ B (t i)) P) := by
  rw [map_sum, eval_eq (f := P), map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_monomial, Finsupp.prod]
  simp_rw [← map_pow (algebraMap κ B)]
  rw [← map_prod (algebraMap κ B) (fun i => t i ^ u i), mul_comm (coeff u P),
    ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]

end

end Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
