import Desingularization.SemistableReduction.CubeCharts.MonomialsAndModelCenter
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.ProductCubeProperties
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.UnitMultipleMaps
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.pullback_boundaryIdeal_subset (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (z : Subalgebra k K) : Desingularization.LogRegularModels.pullback F.X F.π z ⊆ z := by
  apply spanIn_subset
  rintro f ⟨R, hR, hd, hf⟩
  exact hd.1 ((hL.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isOpenSubspace_self hL F.var) F.idl hR).1 hf)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isModelCenter_unique (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) (h' : IsCenterOnNormalizedBlowup F s w R') : R = R' :=
  (hC.cn.ex hs hw).unique h h'

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isLogRegular_pullback_of_isGoodAtCenter (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) {R : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  obtain ⟨R', h', hg'⟩ := hg
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isModelCenter_unique hC hs hw h h']; exact hg'

end Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
