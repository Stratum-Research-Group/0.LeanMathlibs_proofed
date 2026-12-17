import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.SpanInNormalization
import Desingularization.SemistableReduction.CubeCharts.ProductCubeProperties
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem fun e _ => mul_mem (hF _) (hG _)

theorem hasCoeffsIn_spanIn_of_mapsToUnitMultiple {S : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K} (h : MapsToUnitMultiple (S : Set K) τ m) :
    HasCoeffsIn (Desingularization.LogRegularModels.spanIn S {m}) (τ m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  intro d
  rw [hτ, coeff_C_mul, mem_spanIn_singleton]
  exact ⟨coeff d u, hu d, by ring⟩

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_radical_of_mem_spanIn {R : Subalgebra k K} {I : Set K} (hI : Desingularization.LogRegularModels.spanIn R I ⊆ R) {f : K} (hf : f ∈ Desingularization.LogRegularModels.spanIn R I) :
    f ∈ Desingularization.LogRegularModels.radical R I :=
  ⟨hI hf, 1, by rw [pow_one]; exact hf⟩

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem one_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, mem_spanIn_singleton]; exact ⟨f, hπ hf, by ring⟩⟩⟩

theorem eq_of_isModelCenter (hC : NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) (h' : IsCenterOnNormalizedBlowup F s w R') : R = R' :=
  (hC.cn.ex hs hw).unique h h'

theorem isLogRegular_of_isGoodAtCenter (hC : NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) {R : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  obtain ⟨R', h', hg'⟩ := hg
  rw [eq_of_isModelCenter hC hs hw h h']
  exact hg'

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
