import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.BlowupDimension
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace AdmissibleBlowupDimension

theorem topologicalKrullDim_le_of_isAdmissibleBlowupStep {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (s t : BlowupSequenceState X ι) (hs : AdmissibleBlowupSmoothness.IsSmoothQuasiCompactOver p s) (h : IsAdmissibleBlowupStep p Z s t) :
    topologicalKrullDim t.W ≤ topologicalKrullDim s.W := by
  obtain ⟨h1, h2, h3, -⟩ := hs
  obtain ⟨C, f, hb, hC, -, -, -, -⟩ := h
  have : Smooth (C.subschemeι ≫ (s.π ≫ p)) := hC
  have hsnc : Desingularization.LogResolution.CharZeroEmbeddedResolution.HasStrictNormalCrossingsWith (s.π ≫ p) C [] := Desingularization.LogResolution.CharZeroEmbeddedResolution.hasStrictNormalCrossingsWith_nil_of_smooth (s.π ≫ p) C
  exact Desingularization.LogResolution.CharZeroEmbeddedResolution.topologicalKrullDim_le_of_blowup_strictNormalCrossings (s.π ≫ p) f C [] hsnc hb

end AdmissibleBlowupDimension

theorem admissibleSequenceKrullDimLe : AdmissibleSequenceKrullDimLe.{u} := by
  intro k _ _ X p i1 i2 i3 Z ι M Ex t h n hn
  have key : AdmissibleBlowupSmoothness.IsSmoothQuasiCompactOver p t ∧ topologicalKrullDim t.W ≤ (n : WithBot ℕ∞) := by
    induction h with
    | refl =>
      refine ⟨?_, Desingularization.LogResolution.CharZeroEmbeddedResolution.topologicalKrullDim_le_of_forall_ringKrullDim_stalk_le X _ hn⟩
      have e : (BlowupSequenceState.initial M Ex).π ≫ p = p := Category.id_comp p
      unfold AdmissibleBlowupSmoothness.IsSmoothQuasiCompactOver
      rw [e]
      exact ⟨i1, i2, i3, fun hp => hp⟩
    | tail _ hst ih =>
      exact ⟨AdmissibleBlowupSmoothness.isSmoothQuasiCompactOver_of_isAdmissibleBlowupStep p Z _ _ ih.1 hst, (AdmissibleBlowupDimension.topologicalKrullDim_le_of_isAdmissibleBlowupStep p Z _ _ ih.1 hst).trans ih.2⟩
  exact fun w => (Desingularization.LogResolution.CharZeroEmbeddedResolution.ringKrullDim_stalk_le_topologicalKrullDim t.W w).trans key.2

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
