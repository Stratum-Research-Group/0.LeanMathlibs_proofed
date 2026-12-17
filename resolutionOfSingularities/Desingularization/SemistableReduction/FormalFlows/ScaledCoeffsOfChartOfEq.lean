import Desingularization.SemistableReduction.FormalFlows.ChartOfEq
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum
namespace ScaledCoefficientCharts

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem scaledCoeffs_chartOfEq_of_extendsTo_adjoinTuple {L F₁ : IntermediateField k Ω} {m : ℕ} (bb : Fin m → Ω) (hG : F₁ = adjoinTuple L bb)
    (A : FormalFlow L) (h₁ : L ≤ F₁) (Zs : Set Ω) (hZ : Zs = Set.range bb) (A' : FormalFlow F₁) (hA' : A.ExtendsTo h₁ Zs A')
    (A'' : FormalFlow (adjoinTuple L bb)) (hA'' : A.ExtendsTo le_sup_left (Set.range bb) A'') (C' : MonomialChart (normValuation Ω) F₁) (z : Ω) :
    (ScaledCoeffsInChart A' C' z → ScaledCoeffsInChart A'' (FlowStabilizationCorankSucc.chartOfEq hG C') z) ∧
    (HasUnitScaledCoeff A' C' z → HasUnitScaledCoeff A'' (FlowStabilizationCorankSucc.chartOfEq hG C') z) := by
  have hco : ∀ e (f : adjoinTuple L bb), (FlowStabilizationCorankSucc.axisOfEq hG A').coeff e f = A''.coeff e f := by
    intro e f
    have key := FlowStabilizationCorankSucc.translationCoeffsDeterminedByAdjoin (k := k) (Ω := Ω) L (adjoinTuple L bb) (adjoinTuple L bb) (adjoinTuple L bb) m bb rfl le_rfl le_rfl
      (FlowStabilizationCorankSucc.axisOfEq hG A') A'' ?_ ?_ f e
    · rwa [show inclusion le_rfl f = f from Subtype.ext (IntermediateField.coe_inclusion _ _)] at key
    · intro f e hfL
      have hf1 : ((inclusion h₁ (⟨(f : Ω), hfL⟩ : L) : F₁) : Ω) = ((inclusion le_rfl f : adjoinTuple L bb) : Ω) := by
        rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion]
      rw [FlowStabilizationCorankSucc.axisOfEq_coeff hG A' e _ _ hf1, hA'.2.1]
      have e2 : inclusion le_rfl f = inclusion (le_sup_left : L ≤ adjoinTuple L bb) (⟨(f : Ω), hfL⟩ : L) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion])
      rw [e2, hA''.2.1]
    · intro f hf
      have hmem : (f : Ω) ∈ F₁ := by rw [hG]; exact f.2
      have hv : ((inclusion le_rfl f : adjoinTuple L bb) : Ω) = (f : Ω) := IntermediateField.coe_inclusion _ _
      constructor
      · rw [FlowStabilizationCorankSucc.axisOfEq_toPowerSeries_eq_C_iff hG A' ⟨(f : Ω), hmem⟩ (inclusion le_rfl f) hv.symm]
        exact hA'.2.2 ⟨(f : Ω), hmem⟩ (by rw [hZ]; exact hf)
      · exact hA''.2.2 (inclusion le_rfl f) (by rw [hv]; exact hf)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (scaledCoeffsInChart_congr hco _ _).1 ((FlowStabilizationCorankSucc.scaledCoeffsInChart_axisOfEq_chartOfEq hG C' A' z).2 h)
  · exact (hasUnitScaledCoeff_congr hco _ _).1 ((FlowStabilizationCorankSucc.hasUnitScaledCoeff_axisOfEq_chartOfEq hG C' A' z).2 h)

end ScaledCoefficientCharts
end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
