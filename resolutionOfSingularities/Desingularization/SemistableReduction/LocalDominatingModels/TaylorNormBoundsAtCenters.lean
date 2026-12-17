import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizingOpens
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem modelBoundsTaylorNorm_congr_of_isModelCenter_iff {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (h : ∀ R, IsCenterOnNormalizedBlowup F s w R ↔ IsCenterOnNormalizedBlowup F s' w R) : ModelBoundsTaylorNorm F s J w ↔ ModelBoundsTaylorNorm F s' J w := by
  constructor
  · rintro ⟨R, h1, h2, h3⟩
    exact ⟨R, ((h R).1 ⟨h1, h2⟩).1, h2, h3⟩
  · rintro ⟨R, h1, h2, h3⟩
    exact ⟨R, ((h R).2 ⟨h1, h2⟩).1, h2, h3⟩

theorem isModelCenter_one_of_hasCenter (L : LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {w : Desingularization.LogRegularModels.SeminormPoint k K}
    {R : Subalgebra k K} (hR : R ∈ F.X) (c : w.HasCenter R) : IsCenterOnNormalizedBlowup F (fun R => (R : Set K)) w R :=
  ⟨(L.normalizedBlowupChartDescription.of_princ F.var (isAdmissibleIdeal_top (F := F)).1 hR).2 ⟨1, (spanIn_singleton_one R).symm⟩, c⟩

theorem modelBoundsTaylorNorm_one_of_isPrincipalAt (L : LocalAlgebraInputs k) (C : NormCalculus k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {s : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} {c' : PresentationChain F' F'.X} (hl : IsFrameLocalization A.F F' A.c c' s) (pp : IsPrincipalUniformizer F') {w : A.Point}
    (hw : w ∈ F'.tube F'.X) {R} (hR : R ∈ F'.X) (c : w.HasCenter R) (g : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R) {J : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hJ : A.F.IsAdmissibleIdeal A.space J) (p : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) R) : ModelBoundsTaylorNorm F' (fun R => (R : Set A.K)) (Desingularization.LogRegularModels.pullback A.space J) w := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := LF A s F' c' hl
  obtain ⟨e1, e2⟩ := h4 R (L.valuation_point.cen_loc c) ⟨R, hR, le_rfl, subset_rfl⟩
  have co := isModelCenter_one_of_hasCenter L hR c
  refine C.cn.pr_see pp (isAdmissibleIdeal_top (F := F')) (h6 J hJ).1 hw ⟨R, co, ?_⟩ ⟨R, co, ?_⟩
  · unfold Desingularization.LogRegularModels.IsLogRegular
    rw [e1]
    exact g
  · unfold IsPrincipalAt
    rw [e2 J]
    exact p

end Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
