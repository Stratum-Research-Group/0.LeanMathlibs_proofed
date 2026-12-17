import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesModels

open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
variable (k : Type u) [Field k] (p : ℕ)

def OverconvergentOfArc : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → CharP P p →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (β : σ → MvPowerSeries σ P) (i : σ) (lam : P)
      (φ : σ → MvPowerSeries (Option σ) P), lam ≠ 0 → (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) →
      HasConstantNorm (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))) →
      (∀ a a' : σ → P, (∀ m, ‖a m‖ < 1) → (∀ m, ‖a' m‖ < 1) →
        (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a') → IsLineFlow β i lam φ →
    ∀ (u : σ → PowerSeries P) (f : PowerSeries P) (ρ : ℝ), ρ < 1 →
      (∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ (∀ n, ‖PowerSeries.coeff n (u m)‖ ≤ ρ) ∧
        Filter.Tendsto (fun n => ‖PowerSeries.coeff n (u m)‖) Filter.atTop (nhds 0)) →
      PowerSeries.constantCoeff f = 0 →
      Filter.Tendsto (fun n => ‖PowerSeries.coeff n f‖) Filter.atTop (nhds 0) →
      (∀ m, (subst u (β m) : PowerSeries P) =
        PowerSeries.C (constantCoeff (β m)) + if m = i then PowerSeries.C lam * f else 0) →
      (∃ n, 1 ≤ ‖PowerSeries.coeff n f‖) →
      ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m (e : ℕ), ‖coeff (Finsupp.single none e) (φ m)‖ * r ^ e ≤ ρ'

end Desingularization.SemistableReduction.ArtinSchreierDiscs
