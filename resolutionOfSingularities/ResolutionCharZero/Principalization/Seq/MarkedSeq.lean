import Mathlib
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Coordinates.SNC
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

structure SmoothStep {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : Type (u + 1) where
  center : X.IdealSheafData
  center_smooth : AlgebraicGeometry.Smooth (center.subschemeι ≫ p)
  center_snc : HasSNCWith p center E
  ideal_vanishes : VanishesAlong I center
  obj : Scheme.{u}
  map : obj ⟶ X
  isBlowup : Desingularization.Blowup.IsBlowupAlongIdealSheaf map center
  idealUp : obj.IdealSheafData
  transform_rule : Desingularization.Blowup.exceptionalIdeal map center * idealUp = I.comap map

namespace SmoothStep

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def structMap (s : SmoothStep p I E) : s.obj ⟶ Spec (CommRingCat.of k) := s.map ≫ p

theorem structMap_eq (s : SmoothStep p I E) : s.structMap = s.map ≫ p := rfl

def exceptional (s : SmoothStep p I E) : s.obj.IdealSheafData :=
  Desingularization.Blowup.exceptionalIdeal s.map s.center

theorem exceptional_eq (s : SmoothStep p I E) : s.exceptional = s.center.comap s.map := rfl

def boundary (s : SmoothStep p I E) : List s.obj.IdealSheafData :=
  E.map (Desingularization.Blowup.strictTransform s.map s.center) ++ [s.exceptional]

theorem boundary_eq (s : SmoothStep p I E) :
    s.boundary = E.map (Desingularization.Blowup.strictTransform s.map s.center) ++ [s.exceptional] := rfl

theorem isControlledTransform (s : SmoothStep p I E) :
    IsControlledTransform s.map s.center I s.idealUp := s.transform_rule

end SmoothStep

structure MarkedSeq {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) extends BlowupSeq X where
  ideal : ∀ i : ℕ, (toBlowupSeq.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (toBlowupSeq.obj i).IdealSheafData
  ideal_zero : ideal 0 = I.comap (toBlowupSeq.structMap 0)
  boundary_zero : boundary 0 = E.map (fun D => D.comap (toBlowupSeq.structMap 0))
  center_smooth : ∀ i, i < toBlowupSeq.length →
    AlgebraicGeometry.Smooth
      ((toBlowupSeq.center i).subschemeι ≫ toBlowupSeq.structMap i ≫ p)
  center_snc : ∀ i, i < toBlowupSeq.length →
    HasSNCWith (toBlowupSeq.structMap i ≫ p) (toBlowupSeq.center i) (boundary i)
  ideal_vanishes : ∀ i, i < toBlowupSeq.length →
    VanishesAlong (ideal i) (toBlowupSeq.center i)
  ideal_succ : ∀ i, i < toBlowupSeq.length →
    Desingularization.Blowup.exceptionalIdeal (toBlowupSeq.blowupMap i) (toBlowupSeq.center i) * ideal (i + 1) =
      (ideal i).comap (toBlowupSeq.blowupMap i)
  boundary_succ : ∀ i, i < toBlowupSeq.length →
    boundary (i + 1) =
      (boundary i).map (Desingularization.Blowup.strictTransform (toBlowupSeq.blowupMap i) (toBlowupSeq.center i)) ++
        [Desingularization.Blowup.exceptionalIdeal (toBlowupSeq.blowupMap i) (toBlowupSeq.center i)]

namespace MarkedSeq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def structMapOver (s : MarkedSeq p I E) (i : ℕ) :
    s.toBlowupSeq.obj i ⟶ Spec (CommRingCat.of k) :=
  s.toBlowupSeq.structMap i ≫ p

theorem structMapOver_def (s : MarkedSeq p I E) (i : ℕ) :
    s.structMapOver i = s.toBlowupSeq.structMap i ≫ p := rfl

theorem smooth_centerOver (s : MarkedSeq p I E) (i : ℕ) (h : i < s.toBlowupSeq.length) :
    AlgebraicGeometry.Smooth ((s.toBlowupSeq.center i).subschemeι ≫ s.structMapOver i) :=
  s.center_smooth i h

theorem hasSNCWith_centerOver (s : MarkedSeq p I E) (i : ℕ) (h : i < s.toBlowupSeq.length) :
    HasSNCWith (s.structMapOver i) (s.toBlowupSeq.center i) (s.boundary i) :=
  s.center_snc i h

def exceptional (s : MarkedSeq p I E) (i : ℕ) : (s.toBlowupSeq.obj (i + 1)).IdealSheafData :=
  Desingularization.Blowup.exceptionalIdeal (s.toBlowupSeq.blowupMap i) (s.toBlowupSeq.center i)

theorem exceptional_eq (s : MarkedSeq p I E) (i : ℕ) :
    s.exceptional i = (s.toBlowupSeq.center i).comap (s.toBlowupSeq.blowupMap i) := rfl

theorem isControlledTransform_ideal (s : MarkedSeq p I E) (i : ℕ)
    (h : i < s.toBlowupSeq.length) :
    IsControlledTransform (s.toBlowupSeq.blowupMap i) (s.toBlowupSeq.center i)
      (s.ideal i) (s.ideal (i + 1)) :=
  s.ideal_succ i h

theorem boundary_succ_eq (s : MarkedSeq p I E) (i : ℕ) (h : i < s.toBlowupSeq.length) :
    s.boundary (i + 1) =
      (s.boundary i).map
          (Desingularization.Blowup.strictTransform (s.toBlowupSeq.blowupMap i) (s.toBlowupSeq.center i)) ++
        [s.exceptional i] :=
  s.boundary_succ i h

def finalIdeal (s : MarkedSeq p I E) :
    (s.toBlowupSeq.obj s.toBlowupSeq.length).IdealSheafData :=
  s.ideal s.toBlowupSeq.length

theorem finalIdeal_eq (s : MarkedSeq p I E) :
    s.finalIdeal = s.ideal s.toBlowupSeq.length := rfl

def finalBoundary (s : MarkedSeq p I E) :
    List (s.toBlowupSeq.obj s.toBlowupSeq.length).IdealSheafData :=
  s.boundary s.toBlowupSeq.length

theorem finalBoundary_eq (s : MarkedSeq p I E) :
    s.finalBoundary = s.boundary s.toBlowupSeq.length := rfl

def Resolves (s : MarkedSeq p I E) : Prop := s.finalIdeal = ⊤

theorem resolves_iff (s : MarkedSeq p I E) : s.Resolves ↔ s.finalIdeal = ⊤ := Iff.rfl

end MarkedSeq

end Hironaka
