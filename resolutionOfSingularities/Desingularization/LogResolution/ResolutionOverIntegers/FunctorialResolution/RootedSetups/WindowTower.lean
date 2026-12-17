import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower

section
variable {p : ℕ} [Fact p.Prime]

def towerLevel {s0 : ℕ} (X0 : WindowData.{u} p s0) (Xs : ℕ → Σ s, WindowData.{u} p s) : ℕ → Σ s, WindowData.{u} p s
  | 0 => ⟨s0, X0⟩
  | j + 1 => Xs j

structure WindowTower {s0 : ℕ} (X0 : WindowData.{u} p s0) where
  Xs : ℕ → Σ s, WindowData.{u} p s
  ν : ∀ j, (towerLevel X0 Xs (j + 1)).2.V ⟶ (towerLevel X0 Xs j).2.V

namespace WindowTower
variable {s0 : ℕ} {X0 : WindowData.{u} p s0}

abbrev level (T : WindowTower X0) (j : ℕ) : Σ s, WindowData.{u} p s := towerLevel X0 T.Xs j

end WindowTower

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower
