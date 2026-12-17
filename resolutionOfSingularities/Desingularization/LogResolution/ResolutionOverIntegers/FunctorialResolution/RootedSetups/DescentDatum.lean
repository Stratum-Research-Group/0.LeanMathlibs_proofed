import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower

structure Grading (X : Scheme.{u}) where
  St : Set X.affineOpens
  wt : ∀ U : X.affineOpens, ℤ → AddSubgroup Γ(X, U.1)

structure DescentExponents where
  E1 : ℕ → ℕ
  E2 : ℕ → ℕ
  n1 : ℕ
  eJ : ℕ

structure DescentDatum {p : ℕ} [Fact p.Prime] (κ : TowerConstants) (E : EmbeddedSetup.{u} p) where
  Er : RootedSetup.{u} p
  q : Er.EE ⟶ E.EE
  t : Er.EE ⟶ Spec (CommRingCat.of (RootTorsorRing.{u} p))
  U : TwoTowerData κ Er
  Nu : Scheme.{u}
  ν : Nu ⟶ Er.I.subscheme
  φ : U.Ifff.subscheme ⟶ Nu
  gN : Grading Nu
  gY : Grading U.Ifff.subscheme
  Il : ℕ → U.Ifff.subscheme.IdealSheafData
  Fb : Scheme.{u}
  πb : Fb ⟶ E.I.subscheme

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent
