import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.BlowupSmoothness
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothCenterChart
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.NoetherianBlowup
import Desingularization.HironakaResolution.Blowup.BlowupProper
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace AdmissibleBlowupSmoothness

def IsSmoothQuasiCompactOver {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) {ι : Type} (t : BlowupSequenceState X ι) : Prop :=
  Smooth (t.π ≫ p) ∧ LocallyOfFiniteType (t.π ≫ p) ∧ QuasiCompact (t.π ≫ p) ∧ (IsSeparated p → IsSeparated (t.π ≫ p))

theorem isSmoothQuasiCompactOver_of_isAdmissibleBlowupStep {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (s t : BlowupSequenceState X ι) (hs : IsSmoothQuasiCompactOver p s) (h : IsAdmissibleBlowupStep p Z s t) : IsSmoothQuasiCompactOver p t := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  obtain ⟨C, f, hb, hC, -, hπ, -, -⟩ := h
  have : IsLocallyNoetherian s.W := LocallyOfFiniteType.isLocallyNoetherian (s.π ≫ p)
  have : IsProper f := Desingularization.Blowup.blowupIsProper s.W t.W f C hb
  have : Smooth (C.subschemeι ≫ (s.π ≫ p)) := hC
  have hsnc : Desingularization.LogResolution.CharZeroEmbeddedResolution.HasStrictNormalCrossingsWith (s.π ≫ p) C [] := Desingularization.LogResolution.CharZeroEmbeddedResolution.hasStrictNormalCrossingsWith_nil_of_smooth (s.π ≫ p) C
  have hsm : Smooth (f ≫ (s.π ≫ p)) := Desingularization.LogResolution.CharZeroEmbeddedResolution.smooth_comp_of_isBlowupAlongIdealSheaf hsnc hb
  have e : t.π ≫ p = f ≫ (s.π ≫ p) := by rw [hπ, Category.assoc]
  unfold IsSmoothQuasiCompactOver
  rw [e]
  refine ⟨hsm, inferInstance, inferInstance, fun hp => ?_⟩
  have := h4 hp
  infer_instance

end AdmissibleBlowupSmoothness

theorem admissibleSequenceSmooth : AdmissibleSequenceSmooth.{u} := by
  intro k _ _ X p i1 i2 i3 Z ι M Ex t h
  change AdmissibleBlowupSmoothness.IsSmoothQuasiCompactOver p t
  induction h with
  | refl =>
    have e : (BlowupSequenceState.initial M Ex).π ≫ p = p := Category.id_comp p
    unfold AdmissibleBlowupSmoothness.IsSmoothQuasiCompactOver
    rw [e]
    exact ⟨i1, i2, i3, fun hp => hp⟩
  | tail _ hst ih => exact AdmissibleBlowupSmoothness.isSmoothQuasiCompactOver_of_isAdmissibleBlowupStep p Z _ _ ih hst

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
