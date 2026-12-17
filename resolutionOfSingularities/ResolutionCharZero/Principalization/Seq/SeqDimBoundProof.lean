import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.Sequence
import ResolutionCharZero.Charts.BlowupDim
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Coordinates.SNCUnit
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DimDrop
import ResolutionCharZero.Principalization.Seq.ComponentsAlongSeq
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import ResolutionCharZero.Principalization.Seq.SeqLevels
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem schemeDim_eq_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    schemeDim X = schemeDim Y := by
  have f : ↥X ≃ₜ ↥Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  rw [schemeDim_eq, schemeDim_eq, topologicalKrullDim_eq_of_homeomorph f]

theorem seqDimBound : SeqDimBound.{u} := by
  intro T hT s i
  induction i with
  | zero =>
      intro _
      exact le_of_eq (schemeDim_eq_of_iso s.toBlowupSeq.isoZero)
  | succ n ih =>
      intro hi
      have hlt : n < s.toBlowupSeq.length := hi
      have hn : n ≤ s.toBlowupSeq.length := Nat.le_of_lt hlt
      have hvalid := MarkedTriple.Valid.level effectiveCartierNoComponent hT s n hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (s.stageMap n) :=
        hvalid.locallyOfFiniteType
      have hqc : AlgebraicGeometry.QuasiCompact (s.stageMap n) :=
        hvalid.quasiCompact
      have hsnc : HasSNCWith (s.stageMap n) (s.toBlowupSeq.center n) (s.boundary n) := by
        rw [MarkedBlowupSeq.stageMap_eq]
        exact s.center_snc n hlt
      have hb : schemeDim (s.toBlowupSeq.obj (n + 1)) ≤ schemeDim (s.toBlowupSeq.obj n) :=
        schemeDim_le_of_isBlowup_snc (s.stageMap n) (s.toBlowupSeq.blowupMap n)
          (s.toBlowupSeq.center n) (s.boundary n) hsnc
          (s.toBlowupSeq.isBlowup_blowupMap n hlt)
      exact le_trans hb (ih hn)

private theorem nontrivialPart_eq_nonUnitPart {X : Scheme.{u}} (E : List X.IdealSheafData) :
    MarkedTriple.nontrivialPart E = nonUnitPart E := by
  unfold MarkedTriple.nontrivialPart nonUnitPart
  apply List.filter_congr
  intro D _
  simp

namespace MarkedTriple

theorem validBoundaryReplacement : MarkedTriple.ValidBoundaryReplacement.{u} := by
  intro T E hV hEq
  have hsm : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  have h : nonUnitPart T.boundary = nonUnitPart E := by
    rw [← nontrivialPart_eq_nonUnitPart, ← nontrivialPart_eq_nonUnitPart]
    exact (MarkedTriple.boundaryEquiv_iff T.boundary E).mp hEq
  exact ⟨hV.charZero, hV.locallyOfFiniteType, hV.nonzeroOnComponents, hV.one_le_mult,
    hV.quasiCompact, hV.smooth,
    isSNCPosition_of_nonUnitPart_eq T.structMap T.boundary E h hV.snc⟩

end MarkedTriple

end Hironaka

end
