import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MaximalExtension
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

variable (k : Type u) [Field k] (p : ℕ)

def tangentComparison : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n),
  LargeAction k P → IsSeparatingBasis k t →
  (∀ S S' : ChartPredatum p η t j, S'.M = S.M → ∃ (τ : Fin n → series n P) (τu : Fin j → series j P), IsAutomorphism τ ∧ IsAutomorphism τu ∧
    (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = chartLift hj (τu m)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (S.Φ h)) ∧
  ∀ (S : ChartPredatum p η t j) (a : Fin n → P), IsInDomain a → ∃ (Q : K →ₐ[k] P) (S' : ChartPredatum p Q t j), S'.M = S.M ∧
    (∀ g, ‖Q g‖ = ‖η g‖) ∧ (∀ h : S.M, Q h = evalAt a (S.Φ h)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = comparison (fun l => C (a l) + X l) (S.Φ h)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
