import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MixedPresentations
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels

noncomputable def reduceMod {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (T : A) {σ : Type}
    (F : MvPowerSeries σ K) (hF : CoeffsIn (A : Set K) F) : MvPowerSeries σ (A ⧸ Ideal.span {T}) :=
  fun d => Ideal.Quotient.mk _ ⟨coeff d F, hF d⟩

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
