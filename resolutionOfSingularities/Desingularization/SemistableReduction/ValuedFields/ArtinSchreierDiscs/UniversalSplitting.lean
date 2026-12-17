import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
variable (k : Type u) [Field k] (p : ℕ)

def IsUniversallySplit {P : Type u} [NormedField P] (π : P) (H e y : PowerSeries P) : Prop :=
  PowerSeries.constantCoeff e = 0 ∧ IntegralityCondition e ∧ (∃ n, ‖PowerSeries.coeff n e‖ = 1) ∧
  PowerSeries.coeff 1 e ≠ 0 ∧ IntegralityCondition y ∧ y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H ∧
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q), iso i → ∀ (σ : Type) [Fintype σ]
    (x f : MvPowerSeries σ Q), IntegralityCondition x → constantCoeff x = i (PowerSeries.constantCoeff y) → IntegralityCondition f →
    constantCoeff f = 0 → x ^ p - C (i π ^ (p - 1)) * x = PowerSeries.subst f (PowerSeries.map i H) →
    ∃ θ : MvPowerSeries σ Q, IntegralityCondition θ ∧ constantCoeff θ = 0 ∧
      PowerSeries.subst θ (PowerSeries.map i e) = f ∧ PowerSeries.subst θ (PowerSeries.map i y) = x

def SplitsUniversallyAtPoints : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], LargeAction k P →
    ∀ (π y₀ : P) (H : PowerSeries P), π ≠ 0 → IntegralityCondition H → y₀ ^ p - π ^ (p - 1) * y₀ = PowerSeries.constantCoeff H →
      ‖π‖ < 1 → ‖y₀‖ < 1 →
      {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧ R = {r | 0 < r ∧ r < 1 ∧ SplitsOn p π H e₀ r}}.Finite →
      ∃ e y : PowerSeries P, PowerSeries.constantCoeff e = 0 ∧ PowerSeries.constantCoeff y = y₀ ∧
        ∀ S₀ : P, ‖S₀‖ < 1 →
          IsUniversallySplit p π (recenter (PowerSeries.constantCoeff (recenter S₀ e)) H)
            (recenter S₀ e - PowerSeries.C (PowerSeries.constantCoeff (recenter S₀ e))) (recenter S₀ y)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
