import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PointOnAdjoinEmptyToRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

noncomputable def basePointHom (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : K →ₐ[k] Y.Q.fieldRange :=
  (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y).codRestrict Y.Q.fieldRange.toSubalgebra (fun _ => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)

theorem lt_sq_of_lt_pow_four {θ e₁ J : ℝ≥0} (hθ : θ < e₁ ^ 4) (he : e₁ ≤ J) (hJ1 : J ≤ 1) : θ < J ^ 2 := by
  have he1 : e₁ ≤ 1 := he.trans hJ1
  calc θ < e₁ ^ 4 := hθ
    _ ≤ e₁ ^ 2 := pow_le_pow_of_le_one (by positivity) he1 (by norm_num)
    _ ≤ J ^ 2 := pow_le_pow_left₀ (by positivity) he 2

theorem pos_of_lt_pow_four {θ e₁ : ℝ≥0} (hθ : θ < e₁ ^ 4) : 0 < e₁ := by
  have h : e₁ ≠ 0 := by
    rintro rfl
    simp at hθ
  exact pos_iff_ne_zero.2 h

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
