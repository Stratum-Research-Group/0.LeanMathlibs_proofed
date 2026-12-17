import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EquivariantExtensionExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem GradedEmbedding PointClass sameGradedSetoid residueFieldImage pointClass
universe u v w x y

def IsMoveSystemOfFamilies {k₀ k K κ I : Type*} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ]
    [Algebra k (OfResidueField κ)] {v : AbsoluteValue K ℝ} {N n : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
    [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N)
    (S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n) : Prop :=
  (∀ Q hQ, S.xi (toPointClass Q hQ) = Quotient.mk (sameGradedSetoid k κ v) ⟨Q, hQ⟩) ∧
  (∀ Q hQ, (S.L (S.xi (toPointClass Q hQ)) : Set κ) = residueImage Q) ∧
  (∀ g, g ∈ S.Gp ↔ (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ)) ∧
  (∀ (g : isometries k (OfResidueField κ)) (z : OfResidueField κ), ‖z‖ ≤ 1 →
    S.res g (z.coeff 0) = ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) z).coeff 0) ∧
  ∀ i b Q hQ (a' : Fin N → OfResidueField κ), (∀ j, ‖a' j‖ ≤ 1) →
    S.IsLegal (toPointClass Q hQ) (fun j => (a' j).coeff 0) →
    ∃ Q' hQ', (T i).IsMove b a' Q Q' ∧ S.mv (i, b) (fun j => (a' j).coeff 0) (toPointClass Q hQ) = toPointClass Q' hQ'

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
