import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.MonomialChartOfGaussTuple
import Desingularization.SemistableReduction.StableCharts.UnitBallDynamics
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.Charts

namespace MonomialChartAdjoinGauss

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isAffineModel_sup_and_centerSubalgebra_eq {L : IntermediateField k Ω} {B S : Subalgebra k Ω} (hB : IsAffineModel w L B) (hS : S.FG)
    (hSle : S ≤ localizationAtCenterSubalgebra w B) : IsAffineModel w L (B ⊔ S) ∧ localizationAtCenterSubalgebra w (B ⊔ S) = localizationAtCenterSubalgebra w B := by
  have hle : B ⊔ S ≤ localizationAtCenterSubalgebra w B := sup_le (le_localizationAtCenterSubalgebra B) hSle
  refine ⟨⟨hB.1.sup hS, fun f hf => valuation_le_one_of_mem_localizationAtCenterSubalgebra hB.2.1 f (hle hf), fun f => ⟨fun hf => ?_, ?_⟩⟩,
    le_antisymm (localizationAtCenterSubalgebra_le_of_le hle) (localizationAtCenterSubalgebra_mono le_sup_left)⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
    exact ⟨g, le_sup_left (α := Subalgebra k Ω) hg, h, le_sup_left (α := Subalgebra k Ω) hh, rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact L.div_mem (localizationAtCenterSubalgebra_le_intermediateField hB.le_toSubalgebra (hle hg)) (localizationAtCenterSubalgebra_le_intermediateField hB.le_toSubalgebra (hle hh))

end MonomialChartAdjoinGauss

namespace TowerExtensions

theorem existsProductChartGauss {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Desingularization.PerfectBaseField k]
    [IsAlgClosed Ω] [CompleteSpace Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ExistsProductChartGauss k Ω := by
  intro K C A hA hCR m z r hr hG
  have hP : ExistsProductChartSeeingMonomials k Ω (normValuation Ω) := Desingularization.SemistableReduction.Charts.TrivialOnBase.existsProductChartSeeingMonomials_of_isTrivialOnBase hw
  have hCA := MonomialChartAdjoinGauss.hasMonomialDenominatorsOver_of_localizationAtCenter C A hCR
  obtain ⟨C', hle, hden, hx, hz⟩ := MonomialChartAdjoinGauss.exists_monomialChart_sup_adjoin_of_isGaussTuple hP K C A hCA m z r hr hG
  obtain ⟨B, hB, hBR⟩ := C'.exists_isAffineModel_localRing_eq
  have hS : (A ⊔ Algebra.adjoin k (Set.range z)).FG :=
    hA.1.sup ⟨(Set.finite_range z).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hSle : A ⊔ Algebra.adjoin k (Set.range z) ≤ localizationAtCenterSubalgebra (normValuation Ω) B := hBR ▸ hden.1
  obtain ⟨hA', hctr⟩ := MonomialChartAdjoinGauss.isAffineModel_sup_and_centerSubalgebra_eq hB hS hSle
  refine ⟨C', B ⊔ (A ⊔ Algebra.adjoin k (Set.range z)), hA', ?_, le_sup_right, hden, hle, hx, hz, ?_⟩
  · rw [← coe_localizationAtCenterSubalgebra, hctr, hBR]
  · intro f hf
    obtain ⟨b, hb, hbm, hfb⟩ := hden.2 f hf
    have hAC : A ⊔ Algebra.adjoin k (Set.range z) ≤ C.R ⊔ Algebra.adjoin k (Set.range z) :=
      sup_le_sup_right hCA.1 _
    exact ⟨f * b, hAC hfb, b, hAC hb, hbm, by rw [mul_div_cancel_right₀ _ hbm.ne_zero]⟩

end TowerExtensions

end Desingularization.SemistableReduction.FormalFlows
