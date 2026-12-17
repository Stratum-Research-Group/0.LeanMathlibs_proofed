import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
section
variable (k : Type u) [Field k]
def LogChartUnitExponentMemUnitFace : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChart π A e Q y W a₀ → ∀ R ∈ spec A, ∀ a : Fin r → ℤ, IsUnitIn R (laurentMonomial e a) →
  a ∈ AddSubgroup.closure {b | b ∈ Q ∧ IsUnitIn R (laurentMonomial e b)}
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
