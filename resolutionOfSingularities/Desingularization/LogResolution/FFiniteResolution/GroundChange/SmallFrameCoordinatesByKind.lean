import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinatesExistence
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalityUnderIsometry
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence

variable (p : ℕ) (k : Type u) [Field k]

def RelationConclusionAtLevelsOfKind (κ : Desingularization.LogResolution.DeckTransformations.QuotientKind) : Prop :=
  Desingularization.LogResolution.DeckTransformations.ForallDescentLevel k p κ fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ Y =>
    ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), RelationConclusion p Δ.Fr

def ExistsSmallFrameCoordsAtLevelsOfKind (κ : Desingularization.LogResolution.DeckTransformations.QuotientKind) : Prop :=
  Desingularization.LogResolution.DeckTransformations.ForallDescentLevel k p κ fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ Y =>
    ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F),
      ∃ ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → Y.T.K',
        (∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ) ∧
        ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → Y.T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
          Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → Y.T.K') = Matrix.vecMul (ze b) Δ.Fr.M

variable [Fact p.Prime]

theorem existsSmallFrameCoordsAtLevelsOfKind (κ : Desingularization.LogResolution.DeckTransformations.QuotientKind) : ExistsSmallFrameCoordsAtLevelsOfKind.{u} p k κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hk F Δ
  exact exists_norm_le_groundRadius_vecMul_frameMatrix_eq Y.T.toUltrametricSetting F Δ

theorem preservesResidueOrthonormalityIntoComplete : PreservesResidueOrthonormalityIntoComplete.{u} p := preservesResidueOrthonormality_of_orthonormalXZeroEqOne p (AnchorMovingBasis.orthonormalXZeroEqOneOfIsometry p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
