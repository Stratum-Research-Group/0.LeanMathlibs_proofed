import Desingularization.SemistableReduction.CubeCharts.InvariantUnderUnitBall
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isInvariantUnderUnitBall_of_isLogRefinement (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s s' : Desingularization.LogRegularModels.IdealSheaf k A.K} {ζ : A.Point} (hs : A.F.IsAdmissibleIdeal A.space s)
    (hs' : A.F.IsAdmissibleIdeal A.space s') (hz : ζ ∈ A.F.tube A.space) (href : IsLogRefinement A.F s s') (h : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall A s ζ) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall A s' ζ := by
  obtain ⟨R, hRc, hRg⟩ := h.1
  obtain ⟨S, hS, -⟩ := hC.cn.ex (F := A.F) hs' hz
  have hLogBlowupPoint := (href ζ hz R S hRc hS).2 hRg
  have hg := hC.lb.good A.pp hs hs' hz hRc hS hRg hLogBlowupPoint
  have gd' : IsLogRegularAtCenterOnBlowup A.F s' ζ := ⟨S, hS, hg.1⟩
  refine ⟨gd', fun J hJ => ?_⟩
  have h1 := (hC.num A.K A.j A.F s J hs hJ ζ hz).1.mp (h.2 J hJ)
  refine (hC.num A.K A.j A.F s' J hs' hJ ζ hz).1.mpr ⟨gd', ?_⟩
  rw [(hg.2.2 J hJ).2 1 zero_le_one le_rfl]
  exact h1.2

end Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
