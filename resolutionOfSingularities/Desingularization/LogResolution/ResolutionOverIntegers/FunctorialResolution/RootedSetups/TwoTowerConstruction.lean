import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower

inductive SubdivisionLabel where
  | dim : ℕ → SubdivisionLabel
  | cmp : List (SubdivisionLabel × ℚ) → SubdivisionLabel

structure TowerConstants where
  eps : ℕ
  nmax : ℕ
  r0 : ℕ
  h : ℕ
  N : ℕ
  L : ℕ
  L' : ℕ
  Θ1 : ℕ → WindowConstants
  D1 : ℕ → ℕ
  Θ2 : ℕ → WindowConstants
  D2 : ℕ → ℕ
  E1 : ℕ → ℕ
  E2 : ℕ → ℕ
  n1 : ℕ
  eS : ℕ
  eJ : ℕ
  N0 : ℕ
  EA : List SubdivisionLabel → ℕ
  Ed : ℕ → ℕ

structure TwoTowerData {p : ℕ} [Fact p.Prime] (κ : TowerConstants) (Er : RootedSetup.{u} p) where
  X0 : WindowData.{u} p 1
  e0 : X0.V ⟶ Er.EE
  T1 : WindowTower X0
  J1 : ∀ j, (T1.level j).2.V.IdealSheafData
  K1 : ∀ j, (T1.level j).2.V.IdealSheafData
  firstOpen : WindowData.{u} p (T1.level κ.L).1
  ι : firstOpen.V ⟶ (T1.level κ.L).2.V
  Ka : firstOpen.V.IdealSheafData
  Kb : firstOpen.V.IdealSheafData
  I2 : firstOpen.V.IdealSheafData
  T2 : WindowTower firstOpen
  J2 : ∀ j, (T2.level j).2.V.IdealSheafData
  K2 : ∀ j, (T2.level j).2.V.IdealSheafData
  Ifff : (T2.level κ.L').2.V.IdealSheafData

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower
