import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem eq_of_isRestriction {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {u : B.Point} {z w : A.Point} (hz : IsRestriction i u z) (hw : IsRestriction i u w) :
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

theorem mem_tube_of_isRestriction (Fm : CubeFamilyProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.variety) {z : A.Point} (hz : IsRestriction i u z) :
    z ∈ A.F.tube A.variety := by
  obtain ⟨w, hw, hr, -⟩ := (Fm.cube_properties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [eq_of_isRestriction hz hr]
  exact hw

theorem hasLogCoordinatesAtCenter_of_boundsIdealAt_unitIdeal (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) {w : A.Point} (hw : w ∈ A.F.tube A.variety)
    (h : A.BoundsIdealAt s A.unitIdeal w) : HasLogCoordinatesAtCenter A.F s w :=
  (C.see.ops A s A.unitIdeal A.unitIdeal hs.1 (C.see.st A).1.1 (C.see.st A).1.1 w hw).2.2.2.1.1 h

theorem boundsIdealAt_self (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) {w : A.Point} (hw : w ∈ A.F.tube A.variety)
    (h : HasLogCoordinatesAtCenter A.F s w) : A.BoundsIdealAt s s w :=
  ((C.see.ops A s A.unitIdeal A.unitIdeal hs.1 (C.see.st A).1.1 (C.see.st A).1.1 w hw).2.2.2.2.2 h).1

theorem hasLogCoordinatesAtCenter_of_ballRadiusIsMonomialRoot {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} {z : A.Point} (h : A.BallRadiusIsMonomialRoot t W z) : HasLogCoordinatesAtCenter A.F W z := by
  obtain ⟨x, hx, hc, hg, -⟩ := h
  exact ⟨x, ⟨hx, hc⟩, hg⟩

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
