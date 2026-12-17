import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LocalizingOpen
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem modelBoundsIdealAt_congr {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s s' J : IdealSheaf vk K} {w : SeminormPoint vk K}
    (h : ∀ R, IsCenterOnModel F s w R ↔ IsCenterOnModel F s' w R) : ModelBoundsIdealAt F s J w ↔ ModelBoundsIdealAt F s' J w := by
  constructor
  · rintro ⟨R, h1, h2, h3⟩
    exact ⟨R, ((h R).1 ⟨h1, h2⟩).1, h2, h3⟩
  · rintro ⟨R, h1, h2, h3⟩
    exact ⟨R, ((h R).2 ⟨h1, h2⟩).1, h2, h3⟩

theorem isCenterOnModel_one_of_hasCenter (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {w : SeminormPoint vk K}
    {R : Subalgebra vk.integer K} (hR : R ∈ F.X) (c : w.HasCenter R) : IsCenterOnModel F (fun R => (R : Set K)) w R :=
  ⟨(L.normalizedBlowup_properties.of_princ F.var (isAdmissibleIdeal_top (F := F)).1 hR).2 ⟨1, (span_one R).symm⟩, c⟩

theorem modelBoundsIdealAt_one_of_isPrincipalAt (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (LF : LocalizationProperties vk) {A : LocalizedFrame vk} {s : IdealSheaf vk A.K}
    {F' : EquivariantVarietyWithBoundary vk A.K A.j} {c' : PresentationChain F' F'.X} (hl : IsLocalization A.F F' A.c c' s) (pp : BoundaryIdealIsPrincipal F') {w : A.Point}
    (hw : w ∈ F'.tube F'.X) {R} (hR : R ∈ F'.X) (c : w.HasCenter R) (g : HasLogCoordinates A.boundaryIdeal R) {J : IdealSheaf vk A.K}
    (hJ : A.F.IsAdmissibleIdeal A.variety J) (p : IsPrincipalAt (pullback A.variety J) R) : ModelBoundsIdealAt F' (fun R => (R : Set A.K)) (pullback A.variety J) w := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := LF A s F' c' hl
  obtain ⟨e1, e2⟩ := h4 R (L.valuation_point.cen_loc c) ⟨R, hR, le_rfl, subset_rfl⟩
  have co := isCenterOnModel_one_of_hasCenter L hR c
  refine C.cn.pr_see pp (isAdmissibleIdeal_top (F := F')) (h6 J hJ).1 hw ⟨R, co, ?_⟩ ⟨R, co, ?_⟩
  · unfold HasLogCoordinates
    rw [e1]
    exact g
  · unfold IsPrincipalAt
    rw [e2 J]
    exact p

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal
