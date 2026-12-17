import Mathlib

namespace Desingularization.SemistableReduction.CubeTranslations.CoefficientDivisibility

section
open MvPowerSeries
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

def coeffLift (R : Subalgebra k K) (F : MvPowerSeries σ K) (hF : ∀ d, coeff d F ∈ R) : MvPowerSeries σ R :=
  fun d => ⟨coeff d F, hF d⟩

theorem coeff_coeffLift (R : Subalgebra k K) (F : MvPowerSeries σ K) (hF : ∀ d, coeff d F ∈ R) (d : σ →₀ ℕ) :
    coeff d (coeffLift R F hF) = ⟨coeff d F, hF d⟩ := rfl

end
end Desingularization.SemistableReduction.CubeTranslations.CoefficientDivisibility
