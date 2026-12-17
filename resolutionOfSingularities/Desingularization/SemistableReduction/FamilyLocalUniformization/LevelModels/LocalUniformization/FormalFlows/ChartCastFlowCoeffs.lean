import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.FormalFlows.ChartCast
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace IntegralFlowCoeffs

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flowCoeffsIntegral_and_hasUnitFlowCoeff_chartCast {L F₁ : IntermediateField k Ω} {m : ℕ} (bb : Fin m → Ω) (hG : F₁ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb)
    (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) (h₁ : L ≤ F₁) (Zs : Set Ω) (hZ : Zs = Set.range bb) (A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow F₁) (hA' : A.IsExtendedBy h₁ Zs A')
    (A'' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb)) (hA'' : A.IsExtendedBy le_sup_left (Set.range bb) A'') (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁) (z : Ω) :
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A' C' z → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A'' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast hG C') z) ∧
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A' C' z → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A'' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast hG C') z) := by
  have hco : ∀ e (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb), (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast hG A').coeff e f = A''.coeff e f := by
    intro e f
    have key := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.expansionCoeffUniqueOnAdjoin (k := k) (Ω := Ω) L (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb) m bb rfl le_rfl le_rfl
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast hG A') A'' ?_ ?_ f e
    · rwa [show inclusion le_rfl f = f from Subtype.ext (IntermediateField.coe_inclusion _ _)] at key
    · intro f e hfL
      have hf1 : ((inclusion h₁ (⟨(f : Ω), hfL⟩ : L) : F₁) : Ω) = ((inclusion le_rfl f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb) : Ω) := by
        rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion]
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_coeff hG A' e _ _ hf1, hA'.2.1]
      have e2 : inclusion le_rfl f = inclusion (le_sup_left : L ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb) (⟨(f : Ω), hfL⟩ : L) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion])
      rw [e2, hA''.2.1]
    · intro f hf
      have hmem : (f : Ω) ∈ F₁ := by rw [hG]; exact f.2
      have hv : ((inclusion le_rfl f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bb) : Ω) = (f : Ω) := IntermediateField.coe_inclusion _ _
      constructor
      · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_toPowerSeries_eq_C_iff hG A' ⟨(f : Ω), hmem⟩ (inclusion le_rfl f) hv.symm]
        exact hA'.2.2 ⟨(f : Ω), hmem⟩ (by rw [hZ]; exact hf)
      · exact hA''.2.2 (inclusion le_rfl f) (by rw [hv]; exact hf)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.flowCoeffsIntegral_congr hco _ _).1 ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.flowCoeffsIntegral_cast_iff hG C' A' z).2 h)
  · exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.hasUnitFlowCoeff_congr hco _ _).1 ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasUnitFlowCoeff_cast_iff hG C' A' z).2 h)

end IntegralFlowCoeffs
end PushedValuationInduction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
