import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {p : ℕ} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

def IsFiberPreservingUnderIsometries (S : PowerSeriesModel p ι t j) (hj : j ≤ n) : Prop :=
  (∀ (g : P ≃ₐ[k] P) (a : Fin n → P), (∀ x, ‖g x‖ = ‖x‖) → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → (∀ h : S.M, g (ι h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) →
    (∀ b : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → ∃ b', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' ∧ ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h)) ∧
    ∀ b b' c c' : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c' →
      (∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h)) → (∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum c (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (S.Φ h)) →
      ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔ ∀ m, b' (Fin.castLE hj m) = c' (Fin.castLE hj m)) ∧
      ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → S.M),
        fiberCombinationSupNorm S hj (fun m => b' (Fin.castLE hj m)) (fun s => g (x s)) h =
          fiberCombinationSupNorm S hj (fun m => b (Fin.castLE hj m)) x h) ∧
  (∀ b c : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → (∀ h : S.M, Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum c (S.Φ h)) → b = c) ∧
  ∀ Q : S.M →ₐ[k] P, Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : S.M => ι h) Q → ∃ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)
end

variable (k : Type u) [Field k] (p : ℕ)

def FibersPermutedByIsometries : Prop := ForallValuedFieldPoint k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : PowerSeriesModel p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingTranscendenceBasis k t → IsFiberPreservingUnderIsometries S hj

end Desingularization.SemistableReduction.AnalyticFrames
