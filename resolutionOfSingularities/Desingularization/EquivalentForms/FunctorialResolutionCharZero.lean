import Desingularization.Statements
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

noncomputable def blowupSequenceOfSequenceOfBlowups {X : Scheme.{u}} (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) : BlowupSequence X where
  length := s.length
  tower := s.tower
  isoZero := s.isoZero
  center := s.center
  isBlowup := s.isBlowup

theorem functorialResolutionCharZero_of_strongResolutionOfSingularitiesCharZero (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.StrongResolutionOfSingularitiesCharZero.{u}) :
    FunctorialResolutionCharZero.{u} := by
  obtain ⟨R, h1, h2, h3⟩ := h
  exact ⟨fun k _ _ X f _ _ _ => Desingularization.blowupSequenceOfSequenceOfBlowups (R k X f), h1, h2, h3⟩

end Desingularization
