import Desingularization.SemistableReduction.LevelSubgroups.LevelTaylorProperties
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

variable (k : Type u) [Field k] (p : ℕ)

def StatesDifferByTriangularAut : Prop := ForallValuedFieldPoint k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n),
  Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingTranscendenceBasis k t →
  (∀ S S' : PowerSeriesModel p η t j, S'.M = S.M → ∃ (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu ∧
    (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = extendVars hj (τu m)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (S.Φ h)) ∧
  ∀ (S : PowerSeriesModel p η t j) (a : Fin n → P), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∃ (Q : K →ₐ[k] P) (S' : PowerSeriesModel p Q t j), S'.M = S.M ∧
    (∀ g, ‖Q g‖ = ‖η g‖) ∧ (∀ h : S.M, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + X l) (S.Φ h)

end Desingularization.SemistableReduction.AnalyticFrames
