import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BalancedWordSpecialization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding PreservesGradedClass AreInverseLetters IsAttachedSystem WordSpecializationIsLetter GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

def SpecializationIsLetter {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ]
    [Algebra k (OfResidueField κ)] {I : Type*} {v : AbsoluteValue K ℝ} (v' : Valuation K ℝ≥0) {N n : ℕ} {E : I → Type*}
    [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N) (i₀ : I)
    (S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n) (M : ℕ)
    (u : ∀ y₀ : PointClass k κ v, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀)))
    (h : ∀ y₀ : PointClass k κ v, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) : Prop :=
  ∀ α : Fin (M * N) → k₀, (∀ y₀, MvPolynomial.aeval (fun i => algebraMap k₀ κ (α i)) (u y₀) ≠ 0) →
    ∃ ℓ ℓi : EntireLetter k v' (OfResidueField κ) 1, PreservesGradedClass ℓ ∧ PreservesGradedClass ℓi ∧ IsInverseLetter ℓ ℓi ∧
      (∀ P hP (s : OfResidueField κ), ‖s‖ ≤ 1 → ∃ hQ,
        ((h (toPointClass P hP) (fun i => algebraMap k₀ κ (α i)) (s.coeff 0)).1 ⟨toPointClass P hP, rfl⟩).1 =
          toPointClass (ℓ.act P ![s]) hQ) ∧
      ∀ f : K, (∀ i, ∃ χ : (Fin N → OfResidueField κ) → OfResidueField κ, ∀ Q ∈ pointsOver k κ v, ∀ a' Q',
          (T i).IsMove true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
        ∀ P ∈ pointsOver k κ v, ∀ s, (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s f = P f ∧ ℓi.act P s f = P f

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
