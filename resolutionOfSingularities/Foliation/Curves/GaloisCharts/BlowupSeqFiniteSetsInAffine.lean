import Foliation.Curves.GaloisCharts.BlowupFiniteSetsInAffines
import Foliation.Curves.GaloisCharts.ResolutionAsModelOfField
import Foliation.Compat.Blowups.BlowupProper

open AlgebraicGeometry CategoryTheory

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

theorem blowupSeq_finiteSetsInAffineOpen_levels {X : Scheme.{u}} [IsAffine X] [IsLocallyNoetherian X] (s : Hironaka.BlowupSeq X) :
    ∀ i, i ≤ s.length → IsLocallyNoetherian (s.obj i) ∧ FiniteSetsInAffineOpen (s.obj i) := by
  intro i
  induction i with
  | zero =>
    intro _
    haveI : IsAffine (s.obj 0) := IsAffine.of_isIso s.isoZero.hom
    refine ⟨isLocallyNoetherian_of_isOpenImmersion s.isoZero.hom, fun S => ⟨⊤, isAffineOpen_top _, fun _ _ => trivial⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hi)
    have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.blowupMap i) (s.center i) := s.isBlowup i hi
    haveI := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian (s.blowupMap i),
      blowupPreservesFiniteSetsInAffine _ _ (s.blowupMap i) (s.center i) h1 hb h2⟩

theorem blowupSeq_finiteSetsInAffineOpen_top {X : Scheme.{u}} [IsAffine X] [IsLocallyNoetherian X] (s : Hironaka.BlowupSeq X) :
    FiniteSetsInAffineOpen s.top :=
  (blowupSeq_finiteSetsInAffineOpen_levels s s.length le_rfl).2

end Foliation.Curves.GaloisCharts
