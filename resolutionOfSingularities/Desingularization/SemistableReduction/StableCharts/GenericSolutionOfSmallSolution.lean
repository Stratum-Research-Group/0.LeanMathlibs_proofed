import Desingularization.SemistableReduction.StableCharts.LetterMoveClose
import Desingularization.SemistableReduction.StableCharts.SmallSolutions
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem parameterNorm_inv_le_radius (Y : PushedEmbedding X) : Y.ru⁻¹ ≤ X.ρ := by
  rw [inv_le_iff_one_le_mul₀' Y.ru_pos, mul_comm]
  exact Y.ru_gt.le

theorem existsGenericSolution_of_existsSmallSolution (Y : PushedEmbedding X) (h1 : ExistsSmallSolution Y) (h2 : SolutionsGaussOverImage Y) : ExistsGenericSolution Y := fun t => by
  obtain ⟨s, hs, hb⟩ := h1 t
  exact ⟨s, hs, fun i => (hb i).trans (parameterNorm_inv_le_radius Y), h2 t s hs hb⟩

theorem existsGenericSolutionInverse_of_existsSmallSolutionSymm (Y : PushedEmbedding X) (h1 : ExistsSmallSolutionSymm Y) (h2 : SolutionsGaussOverSymmImage Y) : ExistsGenericSolutionInverse Y := fun t => by
  obtain ⟨s, hs, hb⟩ := h1 t
  exact ⟨s, hs, fun i => (hb i).trans (parameterNorm_inv_le_radius Y), h2 t s hs hb⟩

theorem exists_point_apply_eq_eval₂ (Y : PushedEmbedding X) (S : Subalgebra k Ω) (h1S : productChartRing X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π)
    (q : MvPolynomial (Fin N) K) (hq : ∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) :
    ∃ z : productChartRing X.C₁ a, (z : Ω) = eval₂ (K.val : K →+* Ω) a q ∧
      π (Subalgebra.inclusion h1S z) = eval₂ (restrictQ Y : K →+* Ω) a q := by
  let cR : (Fin N →₀ ℕ) → productChartRing X.C₁ a := fun d => ⟨_, firstChart_le_productChartRing X (hq d)⟩
  let aR : Fin N → productChartRing X.C₁ a := fun i => ⟨a i, tuple_mem_productChartRing X.C₁ i⟩
  refine ⟨∑ d ∈ q.support, cR d * ∏ i ∈ d.support, aR i ^ d i, ?_, ?_⟩
  · rw [eval₂_eq]
    simp [cR, aR]
  · have hc : ∀ d, π (Subalgebra.inclusion h1S (cR d)) = restrictQ Y (q.coeff d) := fun d =>
      hπ.2.1 (IntermediateField.inclusion le_sup_left (q.coeff d)) _ (firstChart_le_secondChart X (hq d)) rfl
    have ha' : ∀ i, π (Subalgebra.inclusion h1S (aR i)) = a i := fun i => hπ.2.2 i _ rfl
    rw [eval₂_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul, hc, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, ha']

theorem isIsometricOnAdjoinAndInverse_of_exists_solutions (hB : LargeField k Ω) (htr : Algebra.trdeg k (adjoinTuple K a) < Cardinal.aleph0) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedEmbedding X) (hT : TransportAgreesAtBase Y) (hE : CloseExtensionProperty X) (hST : ExistsGenericSolution Y) (hGenericSolutionInverse : ExistsGenericSolutionInverse Y)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) : IsIsometricOnAdjoinAndInverse Y := by
  intro t b S hS π hπ q hq f' hf'
  obtain ⟨z, hz, hπz⟩ := exists_point_apply_eq_eval₂ Y S (productChartRing_firstChart_le_localHenselization X hS) π hπ q hq
  rw [← hπz]
  rw [← hz] at hf'
  cases b
  · exact norm_point_toAlgEquiv_symm_apply_eq hB htr ha Y hT hE hGenericSolutionInverse hsG t S hS π hπ z f' hf'
  · exact norm_point_toAlgEquiv_apply_eq hB htr ha Y hT hE hST hsG t S hS π hπ z f' hf'

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
