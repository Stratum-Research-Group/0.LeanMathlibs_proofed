import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Mathlib
namespace Desingularization.LogResolution.BirationalAlgebra
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u

namespace FiniteNormalization
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

end FiniteNormalization

end Desingularization.LogResolution.BirationalAlgebra
