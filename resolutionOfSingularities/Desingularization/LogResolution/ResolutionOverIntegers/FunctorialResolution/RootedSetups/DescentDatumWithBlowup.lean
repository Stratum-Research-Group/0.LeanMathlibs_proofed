import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower

structure DescentDatumWithBlowup {p : ℕ} [Fact p.Prime] (κ : TowerConstants) (E : EmbeddedSetup.{u} p) where
  D : DescentDatum κ E
  FS : Scheme.{u}
  σ : FS ⟶ D.U.Ifff.subscheme

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent
