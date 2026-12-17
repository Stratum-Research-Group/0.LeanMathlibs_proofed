import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LocalizingOpen
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem modelControlsIdealAt_congr {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s s' J : IdealSheaf k K} {w : SeminormPoint k K}
    (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : ModelControlsIdealAt F s J w ↔ ModelControlsIdealAt F s' J w := by
  constructor
  · rintro ⟨R, a1, a2, a3⟩
    exact ⟨R, ((h R).1 ⟨a1, a2⟩).1, a2, a3⟩
  · rintro ⟨R, a1, a2, a3⟩
    exact ⟨R, ((h R).2 ⟨a1, a2⟩).1, a2, a3⟩

theorem isCenterOnModel_one_of_hasCenter (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {w : SeminormPoint k K}
    {R : Subalgebra k K} (hR : R ∈ F.X) (c : w.HasCenterOn R) : IsCenterOnBlowup F (fun R => (R : Set K)) w R :=
  ⟨(L.normalizedBlowup.of_princ F.var (isAdmissibleIdeal_top (F := F)).1 hR).2 ⟨1, (spanIn_one R).symm⟩, c⟩

theorem modelControlsIdealAt_one_of_isPrincipalAt (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {s : IdealSheaf k A.K}
    {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X} (hl : IsLocalization A.F F' A.c c' s) (pp : BoundaryIdealPrincipal F') {w : A.Point}
    (hw : w ∈ F'.tube F'.X) {R} (hR : R ∈ F'.X) (c : w.HasCenterOn R) (g : IsLogRegular A.boundaryIdeal R) {J : IdealSheaf k A.K}
    (hJ : A.F.IsAdmissibleIdeal A.space J) (p : IsPrincipalAt (pullback A.space J) R) : ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space J) w := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := LF A s F' c' hl
  obtain ⟨e1, e2⟩ := h4 R (L.valuation_point.cen_loc c) ⟨R, hR, le_rfl, subset_rfl⟩
  have co := isCenterOnModel_one_of_hasCenter L hR c
  refine C.cn.pr_see pp (isAdmissibleIdeal_top (F := F')) (h6 J hJ).1 hw ⟨R, co, ?_⟩ ⟨R, co, ?_⟩
  · unfold IsLogRegular
    rw [e1]
    exact g
  · unfold IsPrincipalAt
    rw [e2 J]
    exact p

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
