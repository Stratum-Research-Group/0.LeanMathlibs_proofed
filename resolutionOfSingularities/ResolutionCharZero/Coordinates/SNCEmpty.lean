import Mathlib
import ResolutionCharZero.Coordinates.EtaleCoords
import ResolutionCharZero.Coordinates.SNC

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem isSNCPositionAt_nil {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsSNCPositionAt p ([] : List X.IdealSheafData) x := by
  obtain ⟨U, m, hxU, _, hc⟩ := exists_etaleChart p x
  obtain ⟨c⟩ := hc
  refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

theorem isSNCPosition_nil {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    IsSNCPosition p ([] : List X.IdealSheafData) := by
  rw [isSNCPosition_iff]
  refine ⟨?_, fun x => isSNCPositionAt_nil p x⟩
  intro D hD
  simp at hD

end Hironaka
