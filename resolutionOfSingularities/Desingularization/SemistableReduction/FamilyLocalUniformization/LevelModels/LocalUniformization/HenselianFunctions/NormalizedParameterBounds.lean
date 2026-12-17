import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.IsometricExtensionOfGaussTuple
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem level_subset_of_le (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) {m l : ℕ} (h : l ≤ m) : X.Lev m ⊆ X.Lev l := by
  induction m with
  | zero => rw [Nat.le_zero.1 h]
  | succ m ih =>
    rcases Nat.lt_or_ge l (m + 1) with hl | hl
    · exact (X.lev_anti m).trans (ih (Nat.lt_succ_iff.1 hl))
    · rw [le_antisymm h hl]

theorem nnnorm_normalizedParameter_eq_inv_radius (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (i : Fin X.e) : ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i‖₊ = Y.ru⁻¹ := by
  obtain ⟨hu, hs, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.nnnorm_gaussVariable_shiftParams_shiftVar Y
  simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter, nnnorm_div, hu, hs i]

theorem nnnorm_normalizedParameter_le_radius (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (i : Fin X.e) : ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i‖₊ ≤ X.ρ := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.nnnorm_normalizedParameter_eq_inv_radius]
  have h := Y.ru_gt
  have hr := Y.ru_pos
  rw [inv_le_iff_one_le_mul₀' hr]
  rw [mul_comm]
  exact h.le

theorem norm_secondScale_mul_normalizedParameter_le_one (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (i : Fin X.e) : ‖((X.ν₂ : K) : Ω) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i‖ ≤ 1 := by
  have h1 := X.ν_le.1
  have h2 : ‖((X.ν₂ : K) : Ω) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i‖₊ ≤ 1 := by
    rw [nnnorm_mul]
    calc ‖((X.ν₂ : K) : Ω)‖₊ * ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i‖₊ ≤ ‖((X.ν₂ : K) : Ω)‖₊ * X.ρ :=
          mul_le_mul_of_nonneg_left (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.nnnorm_normalizedParameter_le_radius Y i) zero_le
      _ = X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := mul_comm _ _
      _ ≤ 1 := h1
  exact_mod_cast h2

theorem isAdmissiblePoint_evalPoint_restrictPoint (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (σ : Fin X.e → Ω) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.extendedMaximalIdeal (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) σ) := by
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂))
    (fun r => ⟨?_, fun hr => ?_⟩) σ hσ
  · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_le_one_of_mem_valuationChart X.C₂ r.2
  · have : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((r : K) : Ω) < 1 := hr
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] at this
    show ‖((r : K) : Ω)‖ < 1
    exact_mod_cast this

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
