import Mathlib
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
noncomputable section

namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField

universe u

structure RatFuncCompleteValuedField (kk : Type u) [Field kk] where
  K : Type u
  [instNontriviallyNormedField : NontriviallyNormedField K]
  [um : IsUltrametricDist K]
  [cs : CompleteSpace K]
  [instAlgebra : Algebra kk K]
  ι : RatFunc kk →ₐ[kk] K
  h1 : ∀ c : kk, c ≠ 0 → ‖algebraMap kk K c‖ = 1
  h2 : ∀ f : K, ‖f‖ ≤ 1 → ∃ c : kk, ‖f - algebraMap kk K c‖ < 1
  h3 : ‖ι RatFunc.X‖ = Real.exp (-1)
  h5 : ∀ f : K, f ≠ 0 → ∃ n : ℤ, ‖f‖ = Real.exp n

attribute [instance] RatFuncCompleteValuedField.instNontriviallyNormedField RatFuncCompleteValuedField.um RatFuncCompleteValuedField.cs RatFuncCompleteValuedField.instAlgebra

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField
