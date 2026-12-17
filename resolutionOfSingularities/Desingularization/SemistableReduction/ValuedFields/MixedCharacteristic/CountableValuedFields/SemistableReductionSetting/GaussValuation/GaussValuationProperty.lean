import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.GaussValuationCharacterization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.GaussValuationFractionField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.GaussValuation.GaussValuation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
open IntermediateField MvPolynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.GaussValuation
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex

theorem gaussValuation_spec (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    gaussValuation p w C := by
  intro _ _ r s x0 W0 hx0 hW0 e he he0
  classical
  have hle : adjoin C (Set.range x0 ∪ Set.range W0) ≤ fractionField C (Sum.elim x0 W0) := by
    rw [← Set.Sum.elim_range, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
  obtain ⟨f, g, hg, rfl⟩ := hle he
  have hval : ∀ Q : MvPolynomial (Fin r ⊕ Fin s) C, aeval (Sum.elim x0 W0) Q ≠ 0 →
      ∃ (γ : C) (d : Fin r →₀ ℕ), γ ≠ 0 ∧
        w (aeval (Sum.elim x0 W0) Q) = w (γ : Ω) * ∏ i, w (x0 i) ^ d i := by
    intro Q hQ
    have hP : sumAlgEquiv C (Fin r) (Fin s) Q ≠ 0 := by
      intro h
      apply hQ
      have hQ0 : Q = 0 := (sumAlgEquiv C (Fin r) (Fin s)).injective (by rw [h, map_zero])
      rw [hQ0, map_zero]
    rw [AbhyankarInequality.sum_algebraMap_eval]
    exact eval_val w C hx0 hW0 _ hP
  have hf : aeval (Sum.elim x0 W0) f ≠ 0 := by
    intro h
    apply he0
    rw [h, zero_div]
  obtain ⟨γ1, d1, hγ1, h1⟩ := hval f hf
  obtain ⟨γ2, d2, hγ2, h2⟩ := hval g hg
  refine ⟨γ1 / γ2, fun i => (d1 i : ℤ) - d2 i, div_ne_zero hγ1 hγ2, ?_⟩
  have hxne : ∀ l, w (x0 l) ≠ 0 := fun l => (Valuation.ne_zero_iff w).2 (hx0.1 l)
  have hc : ((γ1 / γ2 : C) : Ω) = (γ1 : Ω) / (γ2 : Ω) := map_div₀ C.subtype γ1 γ2
  rw [map_div₀, h1, h2, hc, map_div₀]
  simp_rw [zpow_sub₀ (hxne _), zpow_natCast]
  rw [Finset.prod_div_distrib, mul_div_mul_comm]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.GaussValuation
