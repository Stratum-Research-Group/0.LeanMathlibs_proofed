import Mathlib
import ResolutionCharZero.Derivations.DerivFieldBaseChange
import ResolutionCharZero.Derivations.IdealSheafOrder
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem coSupport_withBoundary_baseChangeField (T : MarkedTriple.{u}) (hV : T.Valid)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData) (m : ℕ) :
    coSupport ((T.baseChange K f).withBoundary E').ideal m =
      (baseChangeFieldProj T K f) ⁻¹' coSupport T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  exact coSupport_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal m

end Hironaka
