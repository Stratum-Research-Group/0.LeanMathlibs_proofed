import Foliation.Statement.PrincipalizationRule
import ResolutionCharZero.Resolution.KollarPrincipalization
import ResolutionCharZero.Principalization.Seq.ComponentsAlongSeq
import ResolutionCharZero.Coordinates.SNCEmpty

open AlgebraicGeometry CategoryTheory Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

noncomputable def kollarMarkedSeq (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) : MarkedSeq p I [] :=
  kollarPrincipalization k X p I (effectiveCartierNoComponent X I hI) [] (isSNCPosition_nil p)

open Classical in

noncomputable def kollarPrincipalizationRule : Statement.PrincipalizationRule.{u} := fun k _ _ X p _ _ _ I hI =>
  { seq := (kollarMarkedSeq k X p I hI).toBlowupSeq
    divisors := (kollarMarkedSeq k X p I hI).finalBoundary.filter (fun D => decide (D ≠ ⊤)) }

theorem kollarPrincipalizationRule_seq (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) :
    (kollarPrincipalizationRule k X p I hI).seq = (kollarMarkedSeq k X p I hI).toBlowupSeq := rfl

open Classical in
theorem kollarPrincipalizationRule_divisors (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) :
    (kollarPrincipalizationRule k X p I hI).divisors = (kollarMarkedSeq k X p I hI).finalBoundary.filter (fun D => decide (D ≠ ⊤)) := rfl

end Foliation.AllRanks.Global.PrincipalizationRule
