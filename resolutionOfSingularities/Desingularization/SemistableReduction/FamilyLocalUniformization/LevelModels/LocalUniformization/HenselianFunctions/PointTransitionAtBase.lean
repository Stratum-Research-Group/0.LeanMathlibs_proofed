import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PolydiscCoefficientComparison
open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem pointEqTransitionAtBase (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianIsRestrictedPowerSeries.{u}) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussNormOfRestrictedSeries.{u}) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PointEqTransitionAtBase Y := by
  intro b f hf
  let b₃ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₃ := ⟨(b : K), (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 b.2)⟩
  rw [Y.Q_eq b₃ f hf]
  obtain ⟨c₂, ht₂, hm₂, hs₂⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion.exists_hasSum_expansion_evalPoint hT (X.h₂ true) b
  obtain ⟨c₄, ht₄, hm₄, hs₄⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion.exists_hasSum_expansion_evalPoint hT X.h₄ b₃
  have hiso : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsIsometricPoint (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) K.val := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions.isIsometricPoint_of_norm_eq (fun _ => rfl)
  have hag : ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
      X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b =
        X.T₄ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃ := by
    intro s hs
    have e₂ := congrArg (fun g => g b) ((X.h₂ true).act K.val s hiso hs)
    have e₄ := congrArg (fun g => g b₃) (X.h₄.act K.val s hiso hs)
    simp only [if_true] at e₂
    exact e₂.trans e₄.symm
  have hc := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion.coeff_mul_pow_degree_eq_of_eqOn_polydisc hB hG X c₂ c₄ ((X.ν₂ : K) : Ω) ((X.ν₄ : K) : Ω) (X.ν₂ : K).2 (X.ν₄ : K).2
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_le_one_of_mem_valuationChart X.C₂ X.ν₂.2) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_le_one_of_mem_valuationChart X.C₄ X.ν₄.2) ht₂ ht₄ hm₂ hm₄
    (fun s => X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b)
    (fun s => X.T₄ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃)
    (fun s hs => hs₂ _ hs) (fun s hs => hs₄ _ hs) hag
  have h2 := hs₂ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.norm_secondScale_mul_normalizedParameter_le_one Y)
  have h4 := hs₄ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion.norm_fourthScale_mul_normalizedParameter_le_one Y)
  have e : (fun d => c₂ d * ∏ i, (((X.ν₂ : K) : Ω) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i) ^ d i) =
      fun d => c₄ d * ∏ i, (((X.ν₄ : K) : Ω) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i) ^ d i := by
    funext d
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion.prod_mul_pow_eq_pow_degree_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion.prod_mul_pow_eq_pow_degree_mul, ← mul_assoc, ← mul_assoc, hc d]
  rw [e] at h2
  exact h2.unique h4

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
