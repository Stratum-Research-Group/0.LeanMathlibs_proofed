import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isRestriction_unique {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {u : B.Point} {z w : A.Point} (hz : IsRestriction i u z) (hw : IsRestriction i u w) :
    z = w := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := z
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h1', h2'⟩ := hw
  simp only at h1 h2 h1' h2'
  subst h1 h1'
  have : v = v' := funext fun f => (h2 f).trans (h2' f).symm
  subst this
  rfl

theorem mem_tube_of_isRestriction (Fm : CubeTorusBallProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.space) {z : A.Point} (hz : IsRestriction i u z) :
    z ∈ A.F.tube A.space := by
  obtain ⟨w, hw, hr, -⟩ := (Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [isRestriction_unique hz hr]
  exact hw

theorem isGoodAtCenter_of_modelBoundsTaylorNorm_unitIdeal (C : NormCalculus k) {A : LocalizedFrame k} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : A.ModelBoundsTaylorNorm s A.unitIdeal w) : IsLogRegularAtCenterOnBlowup A.F s w :=
  (C.see.ops A s A.unitIdeal A.unitIdeal hs.1 (C.see.st A).1.1 (C.see.st A).1.1 w hw).2.2.2.1.1 h

theorem modelBoundsTaylorNorm_self_of_isGoodAtCenter (C : NormCalculus k) {A : LocalizedFrame k} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : IsLogRegularAtCenterOnBlowup A.F s w) : A.ModelBoundsTaylorNorm s s w :=
  ((C.see.ops A s A.unitIdeal A.unitIdeal hs.1 (C.see.st A).1.1 (C.see.st A).1.1 w hw).2.2.2.2.2 h).1

theorem isGoodAtCenter_of_hasTaylorRadiusFormula {A : LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} {z : A.Point} (h : A.HasTaylorRadiusFormula t W z) : IsLogRegularAtCenterOnBlowup A.F W z := by
  obtain ⟨x, hx, hc, hg, -⟩ := h
  exact ⟨x, ⟨hx, hc⟩, hg⟩

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
