import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundTies
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.ContractionFlows.VisibleFlows
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems

variable (p : ℕ)

def RelationConclusion {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] (F : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.FFiniteGroundFrame p E κ) : Prop :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.EmbeddingPairsAgreeOnRelationCoeffs p (groundFrameToFrameData F)

def ExistsEtaleExtensionContainingFrame : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (κ : Type u) [Field κ] (F : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.FFiniteGroundFrame p E κ) (T : E →+* Kb)
    (K'' Kc : Subfield Kb) (j e e' : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (b : Fin e' → Kb) (alc : κ →+* Kb)
    (ze : Fin F.e'' → Fin F.m → E),
    F.ReducedIdealCharacterization → Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsWound F.Ibar →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T' : E →+* H),
      (∀ y, ‖T' y‖ = ‖y‖) → F.PreservesResidueOrthonormality T') →
    RelationConclusion p F →
    (∀ b l, ‖ze b l‖ ≤ F.ρ) →
    (∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin F.m → E)) (fun r => F.a r) (F.ssIdx b) -
        F.al (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → E) = Matrix.vecMul (ze b) F.M) →
    (∀ x, ‖T x‖ = ‖x‖) → Desingularization.AbsorbingWords.SphericallyComplete K'' → (∀ x ∈ F.P, T x ∈ K'') →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u'' → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u'' a : Kb)) s) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (F.u a)) b) →
    (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) →
    (∀ i, T (F.a (F.tIdx i) ⟨0, F.m_pos⟩) ∈ Kc) →
    (∀ c, alc c ∈ Kc ∧ ‖alc c‖ ≤ 1) → (∀ i, alc (F.s0 i) = T (F.al (F.s0 i))) →
    (∃ r : ℝ, r < 1 ∧ ∀ c, ‖alc c - T (F.al c)‖ ≤ r) →
    ∃ (θ : Kb) (g : Polynomial Kc) (K1 : Subfield Kb), K1 = Kc ⊔ Subfield.closure {θ} ∧
      g.Monic ∧ (∀ i, ‖g.coeff i‖ ≤ 1) ∧ Polynomial.aeval θ g = 0 ∧
      ‖Polynomial.aeval θ (Polynomial.derivative g)‖ = 1 ∧ (∀ r l, T (F.a r l) ∈ K1) ∧
      ∃ M', Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsLowerTriangularOver K1 (fun a => T (F.M a a)) M' ∧ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsFrameDistLE M' (F.M.map T) 1

theorem existsEtaleExtensionContainingFrame_of_frameExtension (h : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsEtaleFrameExtensionOfOrthoBasis.{u} p) : ExistsEtaleExtensionContainingFrame.{u} p := by
  intro E Kb _ _ _ _ _ _ κ _ F T K'' Kc j e e' u'' s b alc ze hI hW hON hR hze hrow hT hK hP hu hus hub hKc hta hal
    hs0 hr
  exact h E Kb κ (groundFrameToFrameData F) T K'' Kc j e e' u'' s b alc ze hI hW hON hR hze hrow hT hK hP hu hus hub hKc hta hal hs0 hr

def PreservesResidueOrthonormalityIntoComplete : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] (κ : Type u) [Field κ]
    (F : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.FFiniteGroundFrame p E κ), Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) →
    ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → F.PreservesResidueOrthonormality T

theorem preservesResidueOrthonormality_of_orthonormalXZeroEqOne (h : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.OrthonormalXZeroEqOneOfIsometry.{u} p) : PreservesResidueOrthonormalityIntoComplete.{u} p := by
  intro E _ _ _ _ κ _ F hs H _ _ _ T hT
  exact h E κ (groundFrameToFrameData F) hs H T hT

variable (k : Type u) [Field k]

def RelationConclusionAtWholeLevels : Prop :=
  Desingularization.LogResolution.DeckTransformations.ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ j _} s _ Y => j = s →
    ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → RelationConclusion p Δ.Fr

def ExistsSmallFrameCoordsAtWholeLevels : Prop :=
  Desingularization.LogResolution.DeckTransformations.ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ j _} s _ Y => j = s →
    ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall →
      ∃ ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → Y.T.K',
        (∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ) ∧
        ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → Y.T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
          Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → Y.T.K') = Matrix.vecMul (ze b) Δ.Fr.M

def RelationConclusionAtFlatLevels : Prop :=
  Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {_ _ _ _ _ _ _ _ _ _ _ _} _ Y =>
    ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Δ.IsWound → RelationConclusion p Δ.Fr

def ExistsSmallFrameCoordsAtFlatLevels : Prop :=
  Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {_ _ _ _ _ _ _ _ _ _ _ _} _ Y =>
    ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Δ.IsWound →
      ∃ ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → Y.T.K',
        (∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ) ∧
        ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → Y.T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
          Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → Y.T.K') = Matrix.vecMul (ze b) Δ.Fr.M

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
