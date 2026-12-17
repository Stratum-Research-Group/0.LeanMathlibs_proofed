import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundDataGroundField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

def ValuationTrivialOnConstants (k : Type u) [Field k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (c : k), c ≠ 0 → v (algebraMap k K c) = 1

theorem valuationTrivialOnConstants_zmod (p : ℕ) [Fact p.Prime] : ValuationTrivialOnConstants.{u} (ULift.{u} (ZMod p)) :=
  fun _K _ _ v c hc => Desingularization.LogResolution.FFiniteRings.GroundFieldChange.valuation_algebraMap_zmod_eq_one p v c hc

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
