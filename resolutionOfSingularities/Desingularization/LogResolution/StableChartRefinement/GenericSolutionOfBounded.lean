import Desingularization.LogResolution.StableChartRefinement.LetterFamilyMoveCancellation
import Desingularization.LogResolution.StableChartRefinement.GenericSolutionPredicates
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem gaussRadius_inv_le_radius (Y : PushedValuation X) : Y.ru⁻¹ ≤ X.ρ := by
  rw [inv_le_iff_one_le_mul₀' Y.ru_pos, mul_comm]
  exact Y.ru_gt.le

theorem existsGenericSolution_of_existsBounded (Y : PushedValuation X) (h1 : ExistsBoundedSolution Y) (h2 : SolutionIsGeneric Y) : ExistsGenericSolution Y := fun t => by
  obtain ⟨s, hs, hb⟩ := h1 t
  exact ⟨s, hs, fun i => (hb i).trans (gaussRadius_inv_le_radius Y), h2 t s hs hb⟩

theorem existsGenericInverseSolution_of_existsBounded (Y : PushedValuation X) (h1 : ExistsBoundedInverseSolution Y) (h2 : InverseSolutionIsGeneric Y) : ExistsGenericInverseSolution Y := fun t => by
  obtain ⟨s, hs, hb⟩ := h1 t
  exact ⟨s, hs, fun i => (hb i).trans (gaussRadius_inv_le_radius Y), h2 t s hs hb⟩

theorem exists_eval₂_point_apply_eq_imageOnBase (Y : PushedValuation X) (S : Subalgebra k Ω) (h1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (q : MvPolynomial (Fin N) K) (hq : ∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) :
    ∃ z : centerSubalgebraSupAdjoin X.C₁ a, (z : Ω) = eval₂ (K.val : K →+* Ω) a q ∧
      π (Subalgebra.inclusion h1S z) = eval₂ (imageOnBase Y : K →+* Ω) a q := by
  let cR : (Fin N →₀ ℕ) → centerSubalgebraSupAdjoin X.C₁ a := fun d => ⟨_, centerRing_firstChart_le_centerSubalgebraAdjoin X (hq d)⟩
  let aR : Fin N → centerSubalgebraSupAdjoin X.C₁ a := fun i => ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩
  refine ⟨∑ d ∈ q.support, cR d * ∏ i ∈ d.support, aR i ^ d i, ?_, ?_⟩
  · rw [eval₂_eq]
    simp [cR, aR]
  · have hc : ∀ d, π (Subalgebra.inclusion h1S (cR d)) = imageOnBase Y (q.coeff d) := fun d =>
      hπ.2.1 (IntermediateField.inclusion le_sup_left (q.coeff d)) _ (centerRing_firstChart_le_secondChart X (hq d)) rfl
    have ha' : ∀ i, π (Subalgebra.inclusion h1S (aR i)) = a i := fun i => hπ.2.2 i _ rfl
    rw [eval₂_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul, hc, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, ha']

theorem automorphismAndInversePreserveGaussNorm_of_solutions (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X) (hST : ExistsGenericSolution Y) (hGenericSolutionInverse : ExistsGenericInverseSolution Y)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) : AutomorphismAndInversePreserveGaussNorm Y := by
  intro t b S hS π hπ q hq f' hf'
  obtain ⟨z, hz, hπz⟩ := exists_eval₂_point_apply_eq_imageOnBase Y S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ q hq
  rw [← hπz]
  rw [← hz] at hf'
  cases b
  · exact norm_apply_toAlgEquiv_symm_eq hB htr ha Y hT hE hGenericSolutionInverse hsG t S hS π hπ z f' hf'
  · exact norm_apply_toAlgEquiv_eq hB htr ha Y hT hE hST hsG t S hS π hπ z f' hf'

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
