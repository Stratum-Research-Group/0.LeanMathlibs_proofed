import Desingularization.LogResolution.PresentationChains.PresentationFamilies
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.BallPresentations
universe u
variable (k : Type u) [Field k]

section
variable {k} {K : Type u} [Field K] [Algebra k K]
def idealPow (I : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => ((Submodule.span R (I R)) ^ n : Submodule R K)
def IsPrincipalAt (J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop := ∃ g, J R = Desingularization.LogRegularModels.spanIn R {g}
def HasLogTaylorExpansion (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : Prop :=
  ∃ (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
    (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation c 1 τ ∧ P _ τ
end

end Desingularization.LogResolution.BallPresentations
