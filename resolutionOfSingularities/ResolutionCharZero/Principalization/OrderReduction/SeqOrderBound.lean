import Mathlib
import ResolutionCharZero.Blowup.Sequence
import ResolutionCharZero.Charts.ControlledTransform
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Derivations.CenterOrderCompare
import ResolutionCharZero.Derivations.ControlledTransformOrderBound
import ResolutionCharZero.Derivations.IdealSheafOrder
import ResolutionCharZero.Principalization.Seq.ComponentsAlongSeq
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import ResolutionCharZero.Principalization.Seq.SeqLevels
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem orderAt_level_le (T : MarkedTriple.{u}) (hT : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) (s : T.Seq) :
    ∀ (i : ℕ), i ≤ s.toBlowupSeq.length →
      ∀ x : ↥(s.toBlowupSeq.obj i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞) := by
  have : CharZero T.base := hT.charZero
  intro i
  induction i with
  | zero =>
      intro _ x
      have : AlgebraicGeometry.IsOpenImmersion s.toBlowupSeq.isoZero.hom := inferInstance
      rw [s.ideal_zero, orderAt_comap_of_isOpenImmersion]
      exact hord _
  | succ n ih =>
      intro hn x
      have hn' : n < s.toBlowupSeq.length := hn
      have hih := ih (le_of_lt hn')
      have hno : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj (n + 1)) :=
        MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hT s (n + 1) hn
      have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSeq.obj (n + 1)) := inferInstance
      have hsm : AlgebraicGeometry.Smooth (s.stageMap n) :=
        MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hT s n (le_of_lt hn')
      have hsnc : HasSNCWith (s.stageMap n) (s.toBlowupSeq.center n) (s.boundary n) := by
        rw [MarkedBlowupSeq.stageMap_eq]
        exact s.center_snc n hn'
      have hle : s.ideal n ≤ s.toBlowupSeq.center n ^ T.mult :=
        le_pow_of_hasSNCWith (s.stageMap n) (s.toBlowupSeq.center n) (s.ideal n)
          (s.boundary n) hsnc T.mult (s.center_order n hn')
      have heq : s.ideal (n + 1) =
          controlledTransform (s.toBlowupSeq.blowupMap n) (s.toBlowupSeq.center n)
            (s.ideal n) T.mult (s.toBlowupSeq.isBlowup_blowupMap n hn') hle :=
        eq_controlledTransform (s.toBlowupSeq.blowupMap n) (s.toBlowupSeq.center n)
          (s.ideal n) T.mult (s.toBlowupSeq.isBlowup_blowupMap n hn') hle
          (s.ideal (n + 1)) (s.ideal_succ n hn')
      rw [heq]
      exact orderAt_controlledTransform_le_of_forall T.base (s.stageMap n)
        (s.toBlowupSeq.blowupMap n) (s.toBlowupSeq.center n) (s.boundary n) hsnc
        (s.toBlowupSeq.isBlowup_blowupMap n hn') (s.ideal n) T.mult hle hih x

end Hironaka
