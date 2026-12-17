import Mathlib
import ResolutionCharZero.Coordinates.FieldBaseChange
import ResolutionCharZero.Descent.FlatTopology
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MarkedTriple

theorem valid_baseChange (T : MarkedTriple.{u}) (hV : T.Valid) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.baseChange L f).Valid := by
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have := hV.quasiCompact
  have hflat : AlgebraicGeometry.Flat (specMapField T.base L f) :=
    specMapField_flat T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.structMap (specMapField T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      locallyOfFiniteType := ?_
      nonzeroOnComponents := ?_
      one_le_mult := hV.one_le_mult
      quasiCompact := ?_
      smooth := ?_
      snc := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.structMap (specMapField T.base L f)))
  · exact hV.nonzeroOnComponents.comap_of_flat
      (pullback.fst T.structMap (specMapField T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.structMap (specMapField T.base L f)))
  · exact smooth_specMapPullback_snd T.structMap (CommRingCat.ofHom f)
  · exact isSNCPosition_comap_specMapPullback T.structMap (CommRingCat.ofHom f) T.boundary hV.snc

end MarkedTriple

end Hironaka
