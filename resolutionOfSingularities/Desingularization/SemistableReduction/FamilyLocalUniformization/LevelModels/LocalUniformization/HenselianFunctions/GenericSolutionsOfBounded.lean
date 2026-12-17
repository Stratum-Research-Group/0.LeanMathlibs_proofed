import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.LetterMoveFamilyMoveInverse
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericAndBoundedSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem inv_radius_le_radius (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Y.ru⁻¹ ≤ X.ρ := by
  rw [inv_le_iff_one_le_mul₀' Y.ru_pos, mul_comm]
  exact Y.ru_gt.le

theorem existsGenericSolution_of_bounded_of_generic (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.ExistsBoundedSolution Y) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.SolutionsGeneric Y) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.ExistsGenericSolution Y := fun t => by
  obtain ⟨s, hs, hb⟩ := h1 t
  exact ⟨s, hs, fun i => (hb i).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.inv_radius_le_radius Y), h2 t s hs hb⟩

theorem existsGenericInverseSolution_of_bounded_of_generic (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.ExistsBoundedInverseSolution Y) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.InverseSolutionsGeneric Y) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.ExistsGenericInverseSolution Y := fun t => by
  obtain ⟨s, hs, hb⟩ := h1 t
  exact ⟨s, hs, fun i => (hb i).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.inv_radius_le_radius Y), h2 t s hs hb⟩

theorem exists_point_apply_eval₂_eq_restrictToBase (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (h1S : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π)
    (q : MvPolynomial (Fin N) K) (hq : ∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) :
    ∃ z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a, (z : Ω) = eval₂ (K.val : K →+* Ω) a q ∧
      π (Subalgebra.inclusion h1S z) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q := by
  let cR : (Fin N →₀ ℕ) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := fun d => ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X (hq d)⟩
  let aR : Fin N → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := fun i => ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩
  refine ⟨∑ d ∈ q.support, cR d * ∏ i ∈ d.support, aR i ^ d i, ?_, ?_⟩
  · rw [eval₂_eq]
    simp [cR, aR]
  · have hc : ∀ d, π (Subalgebra.inclusion h1S (cR d)) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y (q.coeff d) := fun d =>
      hπ.2.1 (IntermediateField.inclusion le_sup_left (q.coeff d)) _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X (hq d)) rfl
    have ha' : ∀ i, π (Subalgebra.inclusion h1S (aR i)) = a i := fun i => hπ.2.2 i _ rfl
    rw [eval₂_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul, hc, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, ha']

theorem familyAndInversePreserveGaussNorm_of_solutions (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (htr : Algebra.trdeg k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) < Cardinal.aleph0) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PointEqTransitionAtBase Y) (hE : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.ExtendsCloseToIsometric X) (hST : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.ExistsGenericSolution Y) (hExistsGenericInverseSolution : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.ExistsGenericInverseSolution Y)
    (hsG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) (fun _ => Y.ru⁻¹)) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyAndInversePreserveGaussNorm Y := by
  intro t b S hS π hπ q hq f' hf'
  obtain ⟨z, hz, hπz⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.exists_point_apply_eval₂_eq_restrictToBase Y S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_firstChart_le_localHenselization X hS) π hπ q hq
  rw [← hπz]
  rw [← hz] at hf'
  cases b
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.norm_apply_aut_symm_eq_norm_apply hB htr ha Y hT hE hExistsGenericInverseSolution hsG t S hS π hπ z f' hf'
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.norm_point_aut_apply_eq hB htr ha Y hT hE hST hsG t S hS π hπ z f' hf'

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
