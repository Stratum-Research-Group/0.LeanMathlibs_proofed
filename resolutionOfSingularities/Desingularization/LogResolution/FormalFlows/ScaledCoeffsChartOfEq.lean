import Desingularization.LogResolution.FormalFlows.ChartOfEq
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement
namespace ScaledCoefficients

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem scaledCoeffs_chartOfEq_of_isExtensionTo {L F₁ : IntermediateField k Ω} {m : ℕ} (bb : Fin m → Ω) (hG : F₁ = adjoinTuple L bb)
    (A : FormalFlow L) (h₁ : L ≤ F₁) (Zs : Set Ω) (hZ : Zs = Set.range bb) (A' : FormalFlow F₁) (hA' : A.IsExtensionTo h₁ Zs A')
    (A'' : FormalFlow (adjoinTuple L bb)) (hA'' : A.IsExtensionTo le_sup_left (Set.range bb) A'') (C' : ValuationChart (normValuation Ω) F₁) (z : Ω) :
    (ScaledCoeffsIntegral A' C' z → ScaledCoeffsIntegral A'' (StabilizingChartTheoremCorankSucc.chartOfEq hG C') z) ∧
    (ExistsScaledCoeffUnit A' C' z → ExistsScaledCoeffUnit A'' (StabilizingChartTheoremCorankSucc.chartOfEq hG C') z) := by
  have hco : ∀ e (f : adjoinTuple L bb), (StabilizingChartTheoremCorankSucc.axisOfEq hG A').coeff e f = A''.coeff e f := by
    intro e f
    have key := StabilizingChartTheoremCorankSucc.translationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω) L (adjoinTuple L bb) (adjoinTuple L bb) (adjoinTuple L bb) m bb rfl le_rfl le_rfl
      (StabilizingChartTheoremCorankSucc.axisOfEq hG A') A'' ?_ ?_ f e
    · rwa [show inclusion le_rfl f = f from Subtype.ext (IntermediateField.coe_inclusion _ _)] at key
    · intro f e hfL
      have hf1 : ((inclusion h₁ (⟨(f : Ω), hfL⟩ : L) : F₁) : Ω) = ((inclusion le_rfl f : adjoinTuple L bb) : Ω) := by
        rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion]
      rw [StabilizingChartTheoremCorankSucc.axisOfEq_coeff hG A' e _ _ hf1, hA'.2.1]
      have e2 : inclusion le_rfl f = inclusion (le_sup_left : L ≤ adjoinTuple L bb) (⟨(f : Ω), hfL⟩ : L) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion])
      rw [e2, hA''.2.1]
    · intro f hf
      have hmem : (f : Ω) ∈ F₁ := by rw [hG]; exact f.2
      have hv : ((inclusion le_rfl f : adjoinTuple L bb) : Ω) = (f : Ω) := IntermediateField.coe_inclusion _ _
      constructor
      · rw [StabilizingChartTheoremCorankSucc.expansion_axisOfEq_eq_C_iff hG A' ⟨(f : Ω), hmem⟩ (inclusion le_rfl f) hv.symm]
        exact hA'.2.2 ⟨(f : Ω), hmem⟩ (by rw [hZ]; exact hf)
      · exact hA''.2.2 (inclusion le_rfl f) (by rw [hv]; exact hf)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (scaledCoeffsIntegral_congr_coeff hco _ _).1 ((StabilizingChartTheoremCorankSucc.scaledCoeffsIntegral_axisOfEq_chartOfEq_iff hG C' A' z).2 h)
  · exact (existsScaledCoeffUnit_congr_coeff hco _ _).1 ((StabilizingChartTheoremCorankSucc.existsScaledCoeffUnit_axisOfEq_chartOfEq_iff hG C' A' z).2 h)

end ScaledCoefficients
end PushedRefinement
end Desingularization.LogResolution.PushedBall
