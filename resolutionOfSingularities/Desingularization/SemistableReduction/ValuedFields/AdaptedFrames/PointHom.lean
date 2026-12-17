import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {p : ℕ} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

def polynomialHom (S : ChartPredatum p ι t j) (hj : j ≤ n) : Prop :=
  (∀ (g : P ≃ₐ[k] P) (a : Fin n → P), (∀ x, ‖g x‖ = ‖x‖) → IsInDomain a → (∀ h : S.M, g (ι h) = evalAt a (S.Φ h)) →
    (∀ b : Fin n → P, IsInDomain b → ∃ b', IsInDomain b' ∧ ∀ h : S.M, g (evalAt b (S.Φ h)) = evalAt b' (S.Φ h)) ∧
    ∀ b b' c c' : Fin n → P, IsInDomain b → IsInDomain b' → IsInDomain c → IsInDomain c' →
      (∀ h : S.M, g (evalAt b (S.Φ h)) = evalAt b' (S.Φ h)) → (∀ h : S.M, g (evalAt c (S.Φ h)) = evalAt c' (S.Φ h)) →
      ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔ ∀ m, b' (Fin.castLE hj m) = c' (Fin.castLE hj m)) ∧
      ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → S.M),
        blockBound S hj (fun m => b' (Fin.castLE hj m)) (fun s => g (x s)) h =
          blockBound S hj (fun m => b (Fin.castLE hj m)) x h) ∧
  (∀ b c : Fin n → P, IsInDomain b → IsInDomain c → (∀ h : S.M, evalAt b (S.Φ h) = evalAt c (S.Φ h)) → b = c) ∧
  ∀ Q : S.M →ₐ[k] P, IsNear (fun h : S.M => ι h) Q → ∃ b, IsInDomain b ∧ ∀ h, Q h = evalAt b (S.Φ h)
end

variable (k : Type u) [Field k] (p : ℕ)

def pointHom : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j), LargeAction k P → IsSeparatingBasis k t → polynomialHom S hj

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
