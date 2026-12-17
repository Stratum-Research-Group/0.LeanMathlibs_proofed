import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAndValuativeTopologyProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem eq_of_isRestriction {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {u : B.Point} {z w : A.Point} (hz : IsRestriction i u z) (hw : IsRestriction i u w) :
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

theorem mem_tube_of_isRestriction (Fm : FamilyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.space) {z : A.Point} (hz : IsRestriction i u z) :
    z ∈ A.F.tube A.space := by
  obtain ⟨w, hw, hr, -⟩ := (Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [eq_of_isRestriction hz hr]
  exact hw

theorem isLogRegularAtCenter_of_isDominatedAt_oneIdeal (C : OrderCalculus k) {A : LocalizedFrame k} {s : IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : A.IsDominatedAt s A.oneIdeal w) : IsLogRegularAtCenter A.F s w :=
  (C.see.ops A s A.oneIdeal A.oneIdeal hs.1 (C.see.st A).1.1 (C.see.st A).1.1 w hw).2.2.2.1.1 h

theorem isDominatedAt_self_of_isLogRegularAtCenter (C : OrderCalculus k) {A : LocalizedFrame k} {s : IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : IsLogRegularAtCenter A.F s w) : A.IsDominatedAt s s w :=
  ((C.see.ops A s A.oneIdeal A.oneIdeal hs.1 (C.see.st A).1.1 (C.see.st A).1.1 w hw).2.2.2.2.2 h).1

theorem isLogRegularAtCenter_of_hasBallRadius {A : LocalizedFrame k} {t W : IdealSheaf k A.K} {z : A.Point} (h : A.HasBallRadius t W z) : IsLogRegularAtCenter A.F W z := by
  obtain ⟨x, hx, hc, hg, -⟩ := h
  exact ⟨x, ⟨hx, hc⟩, hg⟩

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
