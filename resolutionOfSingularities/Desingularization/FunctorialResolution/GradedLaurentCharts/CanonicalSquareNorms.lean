import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareDirections
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareLocalization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.CanonicalSquareNorms
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartNodes_canonical_under_square_list : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderSquareList.{u} := by
  intro k _ A _ _ _ r _ Sj IW pw _ CI Dom cidx Dset A' _ _ _ P' _ hkA' φ₁ φ₂ _ _ a ha B N N' D _ hN hN' hcan F F'
    hF hF'
  have hI := hN.2.2.1
  have hI' := hN'.2.2.1
  have hC := hN.2.1
  have hC' := hN'.2.1
  have hS := hcan.2.2.1
  have d1 := hcan.1.elim fun c1 h1 => h1.elim fun m1 hm1 => hcan.2.1.elim fun c2 h2 => h2.elim fun m2 hm2 =>
    (hcan.2.2.2.2.2.2.2.1).elim fun ψ₁ hψ₁ => (hcan.2.2.2.2.2.2.2.2).elim fun ψ₂ hψ₂ =>
      And.intro
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.node_direction_agrees hI hI' hC' φ₁ φ₂ B _ _ hS hm1.1 hm1.2.1 hm1.2.2 hm2.1 hm2.2.1 hm2.2.2 ψ₁ hψ₁.1 ψ₂ hψ₂.1 hψ₂.2 hF hF')
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.node_direction_agrees hI' hI hC φ₂ φ₁ B _ _ hS hm2.1 hm2.2.1 hm2.2.2 hm1.1 hm1.2.1 hm1.2.2 ψ₂ hψ₂.1 ψ₁ hψ₁.1 hψ₁.2 hF' hF)
  have ha0 : algebraMap A' (FractionRing A') a ≠ 0 := by
    intro h0
    refine ha ?_
    rw [(IsFractionRing.injective A' (FractionRing A')) (h0.trans (map_zero _).symm)]
    exact P'.zero_mem
  have hST := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_pow_mul_mem_of_mem_adjoin_inv hkA' ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set _)) a ha0
  have l1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_uniform_pow_mul_mem a _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F) φ₁ fun g hg => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_pow_mul_mem_span a hST _ _ (d1.1 g hg)
  have l2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_uniform_pow_mul_mem a _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.weightTwoCoefficients F') φ₂ fun g hg => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_pow_mul_mem_span a hST _ _ (d1.2 g hg)
  refine l1.elim fun M1 hM1 => l2.elim fun M2 hM2 => ⟨a ^ (M1 + M2), ?_, ?_, ?_⟩
  · exact fun h => ha (‹P'.IsPrime›.mem_of_pow_mem _ h)
  · intro x hx
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.pow_mul_mem_span_of_forall a _ _ M1 (by rintro y ⟨g, hg, rfl⟩; exact hM1 g hg) x hx
    rw [Submodule.restrictScalars_mem, Algebra.smul_def, map_pow, pow_add, mul_comm (_ ^ M1), mul_assoc]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem _ a M2⟩ : Algebra.adjoin A' _) h1
  · intro x hx
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.pow_mul_mem_span_of_forall a _ _ M2 (by rintro y ⟨g, hg, rfl⟩; exact hM2 g hg) x hx
    rw [Submodule.restrictScalars_mem, Algebra.smul_def, map_pow, pow_add, mul_assoc]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem _ a M1⟩ : Algebra.adjoin A' _) h1

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.CanonicalSquareNorms
