import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
open scoped NNReal

universe u

namespace Desingularization.LogResolution.AlgClosedValuedFields

def ThickOfFinitePBasis : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p] (v : Valuation K ℝ≥0),
    HasFinitePBasis K → Desingularization.LogResolution.ThickLocalUniformization.IsThick p v → HasBoundedDerivations k v

def PolynomialActionTransfer : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p] (v : Valuation K ℝ≥0),
    PolynomialAction k v → Desingularization.LogResolution.FFiniteRings.GroundFieldChange.HasPolynomialFamily p v

end Desingularization.LogResolution.AlgClosedValuedFields
