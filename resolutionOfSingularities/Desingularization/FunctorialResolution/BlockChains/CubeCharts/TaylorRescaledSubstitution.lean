import Desingularization.SemistableReduction.CubeCharts.TaylorRescaledSubstitution
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.ProductCubeProperties
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.SpanInNormalization
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.eq_of_isModelCenter (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) (h' : IsCenterOnNormalizedBlowup F s w R') : R = R' :=
  (hC.cn.ex hs hw).unique h h'

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isLogRegular_of_isGoodAtCenter (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) {R : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  obtain ⟨R', h', hg'⟩ := hg
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.eq_of_isModelCenter hC hs hw h h']
  exact hg'

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
