import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConcreteSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField SupportInValueGroup ExistsConcreteSystem CoeffsInBaseField GradedEmbedding PointClass sameGradedSetoid residueFieldImage pointClass
universe u w x y

def ExistsMoveSystemOfFamilies : Prop :=
  ∀ (k₀ k : Type u) (K : Type w) (κ : Type u) [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K]
    [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [IsAlgClosed κ] [Algebra.EssFiniteType k K]
    (p : ℕ) [Fact p.Prime] [CharP k₀ p], CompatibleResidueGround k₀ k κ → ExponentsInValueGroup k κ →
    ∀ (n : ℕ), Algebra.trdeg k K ≤ n → ¬ (AlgebraicIndependent.matroid k₀ κ).IsRkFinite univ →
    ∀ (v : AbsoluteValue K ℝ) (I : Type x) (N : ℕ) (E : I → Type y) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N),
    ∃ S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n,
      (∀ Q hQ, S.xi (toPointClass Q hQ) = Quotient.mk (sameGradedSetoid k κ v) ⟨Q, hQ⟩) ∧
      (∀ Q hQ, (S.L (S.xi (toPointClass Q hQ)) : Set κ) = residueImage Q) ∧
      (∀ g, g ∈ S.Gp ↔ (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ)) ∧
      (∀ (g : isometries k (OfResidueField κ)) (z : OfResidueField κ), ‖z‖ ≤ 1 →
        S.res g (z.coeff 0) = ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) z).coeff 0) ∧
      (∀ i b Q hQ (a' : Fin N → OfResidueField κ), (∀ j, ‖a' j‖ ≤ 1) →
        S.IsLegal (toPointClass Q hQ) (fun j => (a' j).coeff 0) →
        ∃ Q' hQ', (T i).IsMove b a' Q Q' ∧
          S.mv (i, b) (fun j => (a' j).coeff 0) (toPointClass Q hQ) = toPointClass Q' hQ') ∧
      S.ConnectedSubgroupsNilpotent

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
