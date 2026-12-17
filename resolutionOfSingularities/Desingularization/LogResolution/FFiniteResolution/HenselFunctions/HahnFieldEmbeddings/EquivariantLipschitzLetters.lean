import Desingularization.LogResolution.HahnFieldEmbeddings.BalancedWord
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

def LettersEquivariantLipschitzComposable : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] [IsAlgClosed κ]
    (v : Valuation K ℝ≥0),
    (∀ (e : ℕ) (ℓ : ParametrizedPointMap k v (Desingularization.AbsorbingWords.RealHahnSeries κ) e),
      (∀ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ z, ‖g z‖ = ‖z‖) → ∀ P s, IsIsometricPoint v P →
        (∀ i, ‖s i‖ ≤ 1) → ℓ.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
          (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (ℓ.act P s)) ∧
      ∀ (θ : ℝ) P Q s s', 0 ≤ θ → θ < 1 → IsIsometricPoint v P → (∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) →
        (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ ≤ θ) →
        ∀ f, ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖) ∧
    ∀ (γ : Subfield K), IsFFiniteSubfield γ → (∀ c ∈ γ, v c ≤ 1) →
    ∀ (e : ℕ) (ℓ ℓi : Fin e → ParametrizedPointMap k v (Desingularization.AbsorbingWords.RealHahnSeries κ) 1), (∀ i, (ℓ i).gr = γ ∧ (ℓi i).gr = γ) →
      (∀ i, PreservesResidueClass (ℓ i) ∧ PreservesResidueClass (ℓi i) ∧ IsInversePointMap (ℓ i) (ℓi i)) →
      ∃ Θ Θi : ParametrizedPointMap k v (Desingularization.AbsorbingWords.RealHahnSeries κ) e, PreservesResidueClass Θ ∧ PreservesResidueClass Θi ∧ IsInversePointMap Θ Θi ∧ Θ.gr = γ ∧ Θi.gr = γ ∧
        ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) →
          Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P ∧
          Θi.act P s = (List.finRange e).foldl (fun Q i => (ℓi i).act Q ![s i]) P

end Desingularization.LogResolution.AdditiveWords
