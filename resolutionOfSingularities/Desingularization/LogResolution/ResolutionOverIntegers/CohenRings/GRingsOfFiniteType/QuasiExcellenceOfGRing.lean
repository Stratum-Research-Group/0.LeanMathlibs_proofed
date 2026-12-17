import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem finiteTypeIsQuasiExcellentOfFrobeniusFinite_of_isGRing (h : FiniteTypeIsGRingOfFrobeniusFinite.{u}) : FiniteTypeIsQuasiExcellentOfFrobeniusFinite.{u} := by
  intro A B _ _ _ _ ⟨hN, hG, hJ⟩ hF
  refine ⟨Algebra.FiniteType.isNoetherianRing A B, h A B hN hG hF, ?_⟩
  intro C _ _ _
  letI : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType A C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact hJ C

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
