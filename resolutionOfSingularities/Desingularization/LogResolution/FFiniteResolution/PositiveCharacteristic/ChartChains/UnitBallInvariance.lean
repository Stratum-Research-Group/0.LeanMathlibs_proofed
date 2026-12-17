import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem seminormPoint_ext {w w' : GlobalPresentations.SeminormPoint k K} (hR : w.R = w'.R) (hv : w.v = w'.v) : w = w' := by
  cases w
  cases w'
  cases hR
  cases hv
  rfl

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_of_dominates {w : GlobalPresentations.SeminormPoint k K} {x y : Subalgebra k K} (hw : w.HasCenterOn x) (hd : Dominates x y) :
    w.HasCenterOn y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have hfx : f ∈ x := hd.1 hf
  refine ⟨(hw.2 f hfx).1, ?_⟩
  rw [(hw.2 f hfx).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isInvariantUnderUnitBall_of_isLogRefinement (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {s s' : IdealSheaf k A.K} {ζ : A.Point} (hs : A.F.IsAdmissibleIdeal A.space s)
    (hs' : A.F.IsAdmissibleIdeal A.space s') (hz : ζ ∈ A.F.tube A.space) (href : IsLogRefinement A.F s s') (h : IsInvariantUnderUnitBall A s ζ) :
    IsInvariantUnderUnitBall A s' ζ := by
  obtain ⟨R, hRc, hRg⟩ := h.1
  obtain ⟨S, hS, -⟩ := hC.cn.ex (F := A.F) hs' hz
  have hLogBlowupPoint := (href ζ hz R S hRc hS).2 hRg
  have hg := hC.lb.good A.pp hs hs' hz hRc hS hRg hLogBlowupPoint
  have gd' : IsLogRegularAtCenter A.F s' ζ := ⟨S, hS, hg.1⟩
  refine ⟨gd', fun J hJ => ?_⟩
  have h1 := (hC.num A.K A.j A.F s J hs hJ ζ hz).1.mp (h.2 J hJ)
  refine (hC.num A.K A.j A.F s' J hs' hJ ζ hz).1.mpr ⟨gd', ?_⟩
  rw [(hg.2.2 J hJ).2 1 zero_le_one le_rfl]
  exact h1.2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
