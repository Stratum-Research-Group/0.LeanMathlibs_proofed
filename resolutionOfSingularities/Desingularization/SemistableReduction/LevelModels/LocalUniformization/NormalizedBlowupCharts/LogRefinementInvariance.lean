import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem seminormPoint_ext {w w' : GlobalPrincipalization.SeminormPoint vk K} (hR : w.R = w'.R) (hv : w.v = w'.v) : w = w' := by
  cases w
  cases w'
  cases hR
  cases hv
  rfl

theorem dominates_trans {a b c : Subalgebra vk.integer K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_of_dominates {w : GlobalPrincipalization.SeminormPoint vk K} {x y : Subalgebra vk.integer K} (hw : w.HasCenter x) (hd : Dominates x y) :
    w.HasCenter y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have hfx : f ∈ x := hd.1 hf
  obtain ⟨hA, hB⟩ := hw.2 f hfx
  refine ⟨hA, ?_⟩
  rw [hB]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isInvariantUnderUnitBalls_of_isLogRefinement (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) {s s' : IdealSheaf vk A.K} {ζ : A.Point} (hs : A.F.IsAdmissibleIdeal A.variety s)
    (hs' : A.F.IsAdmissibleIdeal A.variety s') (hz : ζ ∈ A.F.tube A.variety) (href : IsLogRefinement A.F s s') (h : IsInvariantUnderUnitBalls A s ζ) :
    IsInvariantUnderUnitBalls A s' ζ := by
  obtain ⟨R, hRc, hRg⟩ := h.1
  obtain ⟨S, hS, -⟩ := hC.cn.ex (F := A.F) hs' hz
  have hLogBlowupPoint := (href ζ hz R S hRc hS).2 hRg
  have hg := hC.lb.good A.pp hs hs' hz hRc hS hRg hLogBlowupPoint
  have gd' : HasLogCoordinatesAtCenter A.F s' ζ := ⟨S, hS, hg.1⟩
  refine ⟨gd', fun J hJ => ?_⟩
  have h1 := (hC.num A.K A.j A.F s J hs hJ ζ hz).1.mp (h.2 J hJ)
  refine (hC.num A.K A.j A.F s' J hs' hJ ζ hz).1.mpr ⟨gd', ?_⟩
  rw [(hg.2.2 J hJ).2 1 zero_le_one le_rfl]
  exact h1.2

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
