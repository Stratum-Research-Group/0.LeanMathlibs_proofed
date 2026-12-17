import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackSequenceExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.PullbackTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.PullbackBlowupSequenceIsomorphism
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackSequenceCancellation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_cancel {X X' X'' : Scheme.{u}} (φ : X' ⟶ X) (ψ : X'' ⟶ X') [Flat ψ] {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X}
    {s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {t : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X''} (h1 : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ s' s)
    (h2 : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (ψ ≫ φ) t s) : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence ψ t s' := by
  obtain ⟨u', hu'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.exists_pullback_sequence ψ s'
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_transitive φ ψ s s' u' h1 hu'
  exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence.of_isomorphic hu' (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence.isomorphic hc h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_of_flat_square {GY GV LY LV : Scheme.{u}} {U : GY.Opens} (gQ : GY ⟶ GV) (ιY : LY ⟶ GY)
    (ιV : LV ⟶ GV) (L : LY ⟶ LV) (κ : LY ⟶ U) [Flat κ] [Flat L] {σY : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups GY}
    {σV : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups GV} {W : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups U} {SY : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups LY}
    {SV : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups LV} (hκ : κ ≫ U.ι = ιY) (hsq : κ ≫ U.ι ≫ gQ = L ≫ ιV)
    (hW1 : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence U.ι W σY) (hW2 : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (U.ι ≫ gQ) W σV)
    (hY : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence ιY SY σY) (hV : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence ιV SV σV) :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence L SY SV := by
  obtain ⟨Z, hZ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.exists_pullback_sequence κ W
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_transitive U.ι κ σY W Z hW1 hZ
  rw [hκ] at e1
  have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_transitive (U.ι ≫ gQ) κ σV W Z hW2 hZ
  have e3 := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence.of_isomorphic e2 (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence.isomorphic e1 hY)
  rw [hsq] at e3
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_cancel ιV L hV e3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackSequenceCancellation
