import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependenceOfGaussTuple
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ}

theorem norm_evalAlongAlgHom_lt_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1) (φ : B →ₐ[k] Ω)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖φ (p.coeff d)‖ < 1) : ‖evalAlongAlgHom φ a p‖ < 1 := by
  rw [evalAlongAlgHom_eq_sum]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem norm_evalAlongAlgHom_le_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1) (φ : B →ₐ[k] Ω)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖φ (p.coeff d)‖ ≤ 1) : ‖evalAlongAlgHom φ a p‖ ≤ 1 := by
  rw [evalAlongAlgHom_eq_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem aevalOverSubalgebra_eq_evalAlongAlgHom (B : Subalgebra k Ω) (a : Fin N → Ω) (p : MvPolynomial (Fin N) B) :
    aevalOverSubalgebra B a p = evalAlongAlgHom (B.val) a p := by
  rw [aevalOverSubalgebra_apply, evalAlongAlgHom, coe_eval₂Hom]

theorem norm_aevalOverSubalgebra_lt_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖((p.coeff d : B) : Ω)‖ < 1) : ‖aevalOverSubalgebra B a p‖ < 1 := by
  rw [aevalOverSubalgebra_eq_evalAlongAlgHom]
  exact norm_evalAlongAlgHom_lt_one ha _ p h

theorem exists_norm_coeff_eq_one_of_norm_aeval_eq_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (p : MvPolynomial (Fin N) B) (h : ‖aevalOverSubalgebra B a p‖ = 1) :
    ∃ d, ‖((p.coeff d : B) : Ω)‖ = 1 := by
  by_contra hc
  push Not at hc
  have := norm_aevalOverSubalgebra_lt_one ha p fun d => lt_of_le_of_ne (hB1 _ (p.coeff d).2) (hc d)
  rw [h] at this
  exact lt_irrefl _ this

theorem norm_coeff_le_norm_evalAlongAlgHom {F : IntermediateField k Ω} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) F.val a 1)
    {B : Subalgebra k Ω} (φ : B →ₐ[k] Ω) (hφ : ∀ x, φ x ∈ F) (p : MvPolynomial (Fin N) B) (d : Fin N →₀ ℕ) :
    ‖φ (p.coeff d)‖ ≤ ‖evalAlongAlgHom φ a p‖ := by
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let φF : B →+* F := (φ : B →+* Ω).codRestrict F.toSubalgebra hφ
  have h := (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hG).2 (MvPolynomial.map φF p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have hp : ‖∏ i, a i ^ d i‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_pow, ha1, one_pow]
  rw [hp, mul_one, show ((F.val : F →+* Ω).comp φF) = (φ : B →+* Ω) from RingHom.ext fun _ => rfl] at h
  exact h

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords
