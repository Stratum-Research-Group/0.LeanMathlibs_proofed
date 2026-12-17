import Desingularization.LogResolution.AdditivePolynomials.TaylorLevelProperties
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

variable (k : Type u) [Field k] (p : ℕ)

def TangentModelsDifferByTriangularAut : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n),
  Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingBasis k t →
  (∀ S S' : TangentModelData p η t j, S'.M = S.M → ∃ (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu ∧
    (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (S.Φ h)) ∧
  ∀ (S : TangentModelData p η t j) (a : Fin n → P), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∃ (Q : K →ₐ[k] P) (S' : TangentModelData p Q t j), S'.M = S.M ∧
    (∀ g, ‖Q g‖ = ‖η g‖) ∧ (∀ h : S.M, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + X l) (S.Φ h)

end Desingularization.LogResolution.AnalyticFrames
