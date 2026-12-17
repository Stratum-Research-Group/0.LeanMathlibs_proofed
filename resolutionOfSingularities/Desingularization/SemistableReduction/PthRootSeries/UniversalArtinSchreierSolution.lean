import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierTowerDefinitions
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames
variable (k : Type u) [Field k] (p : ℕ)

def IsUniversalArtinSchreierSolution {P : Type u} [NormedField P] (π : P) (H e y : PowerSeries P) : Prop :=
  PowerSeries.constantCoeff e = 0 ∧ CoeffsNormLeOne e ∧ (∃ n, ‖PowerSeries.coeff n e‖ = 1) ∧
  PowerSeries.coeff 1 e ≠ 0 ∧ CoeffsNormLeOne y ∧ y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H ∧
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q), IsIsometric i → ∀ (σ : Type) [Fintype σ]
    (x f : MvPowerSeries σ Q), CoeffsNormLeOne x → constantCoeff x = i (PowerSeries.constantCoeff y) → CoeffsNormLeOne f →
    constantCoeff f = 0 → x ^ p - C (i π ^ (p - 1)) * x = PowerSeries.subst f (PowerSeries.map i H) →
    ∃ θ : MvPowerSeries σ Q, CoeffsNormLeOne θ ∧ constantCoeff θ = 0 ∧
      PowerSeries.subst θ (PowerSeries.map i e) = f ∧ PowerSeries.subst θ (PowerSeries.map i y) = x

def ArtinSchreierUniversalSolutionRecentred : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ (π y₀ : P) (H : PowerSeries P), π ≠ 0 → CoeffsNormLeOne H → y₀ ^ p - π ^ (p - 1) * y₀ = PowerSeries.constantCoeff H →
      ‖π‖ < 1 → ‖y₀‖ < 1 →
      {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧ R = {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H e₀ r}}.Finite →
      ∃ e y : PowerSeries P, PowerSeries.constantCoeff e = 0 ∧ PowerSeries.constantCoeff y = y₀ ∧
        ∀ S₀ : P, ‖S₀‖ < 1 →
          IsUniversalArtinSchreierSolution p π (taylorExpansionAt (PowerSeries.constantCoeff (taylorExpansionAt S₀ e)) H)
            (taylorExpansionAt S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorExpansionAt S₀ e))) (taylorExpansionAt S₀ y)

end Desingularization.SemistableReduction.ArtinSchreierDiscs
