import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelPresentations
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

namespace BoundaryIdealOnBase

theorem boundaryIdeal_eq_groundConstantIdealOnBase {K : Type u} [Field K] [Algebra g.Eb K] {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) :
    ∀ R ∈ F.X, F.π R = groundConstantIdealOnBase g K R := by
  intro R hR
  rw [F.const R hR]
  have hv : g.vE F.ϖ = g.vE g.π := NNReal.coe_injective (F.nrm.trans g.nrm.symm)
  have hπ0 : g.vE g.π ≠ 0 := (g.vE.ne_zero_iff).mpr g.π_ne
  have hϖ0 : F.ϖ ≠ 0 := (g.vE.ne_zero_iff).mp (hv ▸ hπ0)
  have h1 : g.vE (F.ϖ / g.π) ≤ 1 := by rw [map_div₀, hv, div_self hπ0]
  have h2 : g.vE (g.π / F.ϖ) ≤ 1 := by rw [map_div₀, hv, div_self hπ0]
  show (Submodule.span R {algebraMap g.Eb K F.ϖ} : Set K) =
    (Submodule.span R {algebraMap g.Eb K g.π} : Set K)
  congr 1
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_span_singleton.mpr
      ⟨⟨algebraMap g.Eb K (F.ϖ / g.π), ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one R h1⟩, ?_⟩
    show algebraMap g.Eb K (F.ϖ / g.π) * algebraMap g.Eb K g.π = _
    rw [← map_mul, div_mul_cancel₀ _ g.π_ne]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_span_singleton.mpr
      ⟨⟨algebraMap g.Eb K (g.π / F.ϖ), ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one R h2⟩, ?_⟩
    show algebraMap g.Eb K (g.π / F.ϖ) * algebraMap g.Eb K F.ϖ = _
    rw [← map_mul, div_mul_cancel₀ _ hϖ0]

theorem model_eq_formSpace {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) :
    s.𝒳 = L.formSpace X := by
  ext S
  constructor
  · intro hS
    obtain ⟨R, hR, rfl⟩ := s.loc S hS
    exact ⟨R, hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact s.sub R hR

theorem presentationPreserves_of_isPresentationOverForm {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
    {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} (h : IsPresentationOverForm L p) :
    PresentationPreserves L p Set.univ := fun f _ d => by
  obtain ⟨c, hc⟩ := h.1 f d
  exact ⟨c, trivial, hc⟩

end BoundaryIdealOnBase

end Desingularization.SemistableReduction.LevelIdeals
