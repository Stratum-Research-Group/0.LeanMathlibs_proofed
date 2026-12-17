import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleAlgHomExtension
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTuple
import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LogResolution.StableChartRefinement.GaussTupleSubtuple
import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace GaussNormEquality

theorem inj {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω) {e : ℕ} {x : Fin e → Ω}
    (hx : IsGaussTuple (normValuation Ω) Q x 1) : Function.Injective (eval₂Hom (Q : L →+* Ω) x) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext d
  have h := (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hx).2 p d
  rw [show eval₂ (Q : L →+* Ω) x p = 0 from hp, norm_zero] at h
  have hx1 : ∀ i, ‖x i‖ = 1 := fun i => by simpa using (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hx).1 i
  have hm : ‖∏ i, x i ^ d i‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_pow, hx1, one_pow]
  rw [hm, mul_one] at h
  have h0 : Q (p.coeff d) = 0 := norm_le_zero_iff.1 h
  simpa using (map_eq_zero_iff Q Q.toRingHom.injective).1 h0

theorem norm_eval₂_eq_of_isGaussTuple {L : IntermediateField k Ω} (σ : L →ₐ[k] Ω) (hσ : ∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) {e : ℕ}
    {x x' : Fin e → Ω} (hx : IsGaussTuple (normValuation Ω) L.val x 1) (hx' : IsGaussTuple (normValuation Ω) σ x' 1)
    (p : MvPolynomial (Fin e) L) :
    ‖eval₂ (σ : L →+* Ω) x' p‖ = ‖eval₂ (L.val : L →+* Ω) x p‖ :=
  le_antisymm
    (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eval₂_le_of_isGaussTuple (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hx').1 hx (fun c => hσ c) p)
    (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eval₂_le_of_isGaussTuple (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hx).1 hx'
      (fun c => (hσ c).symm) p)

end GaussNormEquality

theorem exists_isometry_extending_of_isGaussTuple (hB : IsLargeHahnField k Ω) {L : IntermediateField k Ω} (hL : IsSmall L)
    (σ : L →ₐ[k] Ω) (hσ : ∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) {e : ℕ} (x x' : Fin e → Ω)
    (hx : IsGaussTuple (normValuation Ω) L.val x 1) (hx' : IsGaussTuple (normValuation Ω) σ x' 1) :
    ∃ ι : Ω ≃ₐ[k] Ω, (∀ z, ‖ι z‖ = ‖z‖) ∧ (∀ z : L, ι z = σ z) ∧ ∀ i, ι (x i) = x' i := by
  obtain ⟨Q, hQL, hQx⟩ := PushedPoint.exists_extend_algHom_adjoinTuple_of_injective σ (GaussNormEquality.inj L.val hx) (GaussNormEquality.inj σ hx')
  have hQc : Q.comp (IntermediateField.inclusion le_sup_left) = σ := AlgHom.ext hQL
  have hQi : ∀ p : MvPolynomial (Fin e) L,
      Q (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.evalTupleHom le_sup_left (PushedPoint.mem_adjoinTuple L x) p) = eval₂ (σ : L →+* Ω) x' p := by
    intro p
    rw [Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.map_evalTupleHom, hQc]
    congr 1
    funext i
    exact hQx i
  have hiso : ∀ z : adjoinTuple L x, ‖Q z‖ = ‖(z : Ω)‖ := by
    intro z
    obtain ⟨p, q, rfl⟩ := Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.exists_eq_evalTupleHom_div le_sup_left (PushedPoint.mem_adjoinTuple L x) le_rfl z
    rw [map_div₀, hQi, hQi, IntermediateField.coe_div, Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.coe_evalTupleHom,
      Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.coe_evalTupleHom, norm_div, norm_div, GaussNormEquality.norm_eval₂_eq_of_isGaussTuple σ hσ hx hx',
      GaussNormEquality.norm_eval₂_eq_of_isGaussTuple σ hσ hx hx']
  obtain ⟨j, hj, hjQ⟩ := hB.ext (adjoinTuple L x) (hL.adjoinTuple x) Q hiso
  refine ⟨j, hj, fun z => ?_, fun i => ?_⟩
  · have := hjQ (IntermediateField.inclusion le_sup_left z)
    rw [hQL] at this
    exact this
  · have := hjQ ⟨x i, PushedPoint.mem_adjoinTuple L x i⟩
    rw [hQx] at this
    exact this

end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
