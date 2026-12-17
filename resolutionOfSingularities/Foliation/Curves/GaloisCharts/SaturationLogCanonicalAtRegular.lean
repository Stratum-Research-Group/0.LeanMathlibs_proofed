import Mathlib
import Foliation.Statement.CurvesReduction
import Foliation.Statement.LogCanonicalModification

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

universe u

def ExistsLogCanonicalSaturationGenerator : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (O : Subalgebra k L),
    IsRegularLocalRing O → (∀ x : L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) →
    ∀ δ : Derivation k L L, δ ≠ 0 → (∀ a ∈ O, δ a ∈ O) → IsLogCanonicalAt k O δ →
    ∃ θ : Derivation k O O, GeneratesSaturation δ θ ∧ LogCanonicalAt θ (maximalIdealOf k O)

end Foliation.Curves.GaloisCharts
