import Mathlib
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
noncomputable section

namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField

universe u

structure CompleteValuedFieldWithParameter (kk : Type u) [Field kk] (F : Type u) [Field F] [Algebra kk F] where
  K : Type u
  [instNontriviallyNormedField : NontriviallyNormedField K]
  [um : IsUltrametricDist K]
  [cs : CompleteSpace K]
  [instAlgebra : Algebra kk K]
  ι : F →ₐ[kk] K
  t : F
  h1 : ∀ c : kk, c ≠ 0 → ‖algebraMap kk K c‖ = 1
  h2 : ∀ f : K, ‖f‖ ≤ 1 → ∃ c : kk, ‖f - algebraMap kk K c‖ < 1
  h3 : ‖ι t‖ = Real.exp (-1)
  h5 : ∀ f : K, f ≠ 0 → ∃ n : ℤ, ‖f‖ = Real.exp n

attribute [instance] CompleteValuedFieldWithParameter.instNontriviallyNormedField CompleteValuedFieldWithParameter.um CompleteValuedFieldWithParameter.cs CompleteValuedFieldWithParameter.instAlgebra

theorem CompleteValuedFieldWithParameter.parameter_ne_zero {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]
    (B : CompleteValuedFieldWithParameter kk F) : B.t ≠ 0 := by
  intro h
  have h3 := B.h3
  rw [h, map_zero, norm_zero] at h3
  exact (Real.exp_pos _).ne h3

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField
