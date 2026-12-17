import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IdealBlowupSequence
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.BlowupSequenceBasic
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.RemoveIsoBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.IsoBlowupRemovalBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.PullbackUpToEmptyCenters
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrongResolution.SequenceIsomorphism
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.PullbackUpToEmptyCentersSupplement
universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

section

section

end

section

theorem _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence.isPullbackUpToEmptyCenters {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'}
    {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X} (h : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ s' s) :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackUpToEmptyCenters φ s' s := by
  unfold _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence at h
  obtain ⟨r, e, h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackUpToEmptyCenters
  refine ⟨r, e, h1, h2, h3, ?_, h5, h6, h7⟩
  intro i hi hno hex
  exact hno ((h4 i hi).mp hex)

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.PullbackUpToEmptyCentersSupplement
