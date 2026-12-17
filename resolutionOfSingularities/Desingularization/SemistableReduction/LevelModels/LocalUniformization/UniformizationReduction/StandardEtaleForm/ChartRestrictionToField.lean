import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.LocalizationAtCenter
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

variable (S : ValuationChart w K)

theorem exists_isAffineModel_chart_ring_eq_localizationAtCenter : ∃ B : Subalgebra (groundValuationRing k w) Ω, IsAffineModel w K B ∧ ∀ f, f ∈ S.R ↔ f ∈ localizationAtCenter w B := by
  obtain ⟨B, hB, hR⟩ := S.aff
  exact ⟨B, hB, fun f => by rw [← SetLike.mem_coe, hR]; rfl⟩

theorem mem_field_of_mem_chart_ring : ∀ f ∈ S.R, f ∈ K := by
  obtain ⟨B, hB, hR⟩ := exists_isAffineModel_chart_ring_eq_localizationAtCenter S
  intro f hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := (hR f).1 hf
  have hgK : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, B.one_mem, (div_one g).symm⟩
  have hhK : h ∈ K := (hB.2.2 h).2 ⟨h, hh, 1, B.one_mem, (div_one h).symm⟩
  exact K.div_mem hgK hhK

noncomputable def boundaryCoordWithComplementInField : Fin (S.r + 1) → K :=
  Fin.cons ⟨S.x0, mem_field_of_mem_chart_ring S _ S.x0_mem.1⟩ fun i => ⟨S.x i, mem_field_of_mem_chart_ring S _ (S.x_mem i).1⟩

theorem boundaryCoordWithComplementInField_zero : (boundaryCoordWithComplementInField S 0 : Ω) = S.x0 := rfl

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter
