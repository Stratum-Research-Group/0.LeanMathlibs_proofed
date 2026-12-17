import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.TorusFamilies.FlattenPowerSeries
import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Etale.Locus
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
import Desingularization.LogResolution.TorusFamilies.CoeffSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MixedPresentations
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsOpenOnZeroLocusOverUnramified (A : Subalgebra k K) {r : ℕ} (C : MixedCoordinates K r) (T : K) : Prop :=
  ∃ (A₁ : Subalgebra k K) (h₀ : Algebra.adjoin k (Set.range C.X ∪ Set.range C.θ) ≤ A₁), A₁ ≤ A ∧
    (Subalgebra.inclusion h₀).toRingHom.FormallyUnramified ∧ (Subalgebra.inclusion h₀).toRingHom.FiniteType ∧
    ∀ P : Ideal A, P.IsPrime → (∀ x : A, (x : K) = T → x ∈ P) → ∀ f : A, ∃ g h : A, h ∉ P ∧ f * h - g ∈ P ∧
      (g : K) ∈ Algebra.adjoin k ((A₁ : Set K) ∪ Set.range C.ω) ∧
      (h : K) ∈ Algebra.adjoin k ((A₁ : Set K) ∪ Set.range C.ω)

def IsOpenOnZeroLocusOverInvariantFunctions (A : Subalgebra k K) {r : ℕ} (C : MixedCoordinates K r) (T : K) (p : Presentation k K) : Prop :=
  ∃ (n : ℕ) (u : Fin n → K), (∀ i, u i ∈ A) ∧ (∀ i, SeriesCongrMod A T (p.τ (u i)) (u i)) ∧
    ∀ P : Ideal A, P.IsPrime → (∀ x : A, (x : K) = T → x ∈ P) → ∀ f : A, ∃ g h : A, h ∉ P ∧ f * h - g ∈ P ∧
      (g : K) ∈ Algebra.adjoin k (Set.range u ∪ Set.range C.ω) ∧
      (h : K) ∈ Algebra.adjoin k (Set.range u ∪ Set.range C.ω)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
