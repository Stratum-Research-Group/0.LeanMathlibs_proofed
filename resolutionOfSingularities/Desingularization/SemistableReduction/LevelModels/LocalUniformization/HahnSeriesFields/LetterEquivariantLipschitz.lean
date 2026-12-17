import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BalancedWordSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientAction
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u v w x

def ExistsWordSpecializationTwoGrounds : Prop :=
  ∀ (k₀ k K κ : Type u) [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K]
    [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed κ] [Algebra.EssFiniteType k K],
    CoeffsInBaseField k₀ k κ → ¬ (AlgebraicIndependent.matroid k₀ κ).IsRkFinite univ →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    (∃ r : K, r ≠ 0 ∧ v' r < 1) →
    ∀ (I : Type x) (N n : ℕ) (E : I → Type u) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N)
      (S : MoveSystem k₀ κ (isometries k (AbsorbingWords.RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n), IsAttachedSystem T S →
      (∀ i, (T i).HasHenselianShape) → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
      (ρ ρi : EntireLetter k v' (AbsorbingWords.RealHahnSeriesField κ) 1), PreservesGradedClass ρ → PreservesGradedClass ρi →
      (∀ b a' Q Q', Q ∈ pointsOverValuation k κ v → (T i₀).IsMove b a' Q Q' →
        Q' = (if b then ρ else ρi).act Q ![a' j₀]) →
      ∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalanced sh →
      (∀ y α, IsGenericBlock k₀ (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      ∃ u h, IsEquivariantExtension S R sh u h ∧ WordSpecializationIsLetter v' T i₀ S M u h

def LetterEquivariantLipschitzAnyAlgebra : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed κ]
    (v : Valuation K ℝ≥0),
    (∀ (e : ℕ) (ℓ : EntireLetter k v (AbsorbingWords.RealHahnSeriesField κ) e),
      (∀ (g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[k] AbsorbingWords.RealHahnSeriesField κ), (∀ z, ‖g z‖ = ‖z‖) → ∀ P s, IsIsometricPoint v P →
        (∀ i, ‖s i‖ ≤ 1) → ℓ.act ((g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ).comp P) (fun i => g (s i)) =
          (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ).comp (ℓ.act P s)) ∧
      ∀ (θ : ℝ) P Q s s', 0 ≤ θ → θ < 1 → IsIsometricPoint v P → (∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) →
        (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ ≤ θ) →
        ∀ f, ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖) ∧
    ∀ (e : ℕ) (ℓ ℓi : Fin e → EntireLetter k v (AbsorbingWords.RealHahnSeriesField κ) 1), (∀ i, PreservesGradedClass (ℓ i) ∧ PreservesGradedClass (ℓi i) ∧
      AreInverseLetters (ℓ i) (ℓi i)) → ∃ Θ Θi : EntireLetter k v (AbsorbingWords.RealHahnSeriesField κ) e, PreservesGradedClass Θ ∧ PreservesGradedClass Θi ∧ AreInverseLetters Θ Θi ∧
        ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) →
          Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P ∧
          Θi.act P s = (List.finRange e).foldl (fun Q i => (ℓi i).act Q ![s i]) P

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
