import Foliation.Compat.Torification.StablePresentations
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Torification
universe u
variable (k : Type u) [Field k]
section
variable {k} {K : Type u} [Field K] [Algebra k K]
end
def IsOpenInNormalizedBlowupOfNormEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W A J₁ J₂ c,
  F.IsNormalizedBlowupModel W → F.IsAdmissibleIdeal W J₁ → F.IsAdmissibleIdeal W J₂ → F.IsAdmissibleIdeal W c → (∀ R ∈ W, Desingularization.SemistableReduction.BallPresentations.mulIdeal J₂ c R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (J₁ R)) →
  Desingularization.LogRegularModels.IsOpenSubspace A (Desingularization.LogRegularModels.normalizedBlowup W J₂) → (∀ R ∈ A, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback W c) R) →
  (∀ w ∈ F.tube A, Desingularization.LogRegularModels.idealNorm W J₁ w = Desingularization.LogRegularModels.idealNorm W (Desingularization.SemistableReduction.BallPresentations.mulIdeal J₂ c) w) → Desingularization.LogRegularModels.IsOpenSubspace A (Desingularization.LogRegularModels.normalizedBlowup W J₁)
end Foliation.Compat.Torification
