import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NormalizedBlowupToricChart
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.LaurentMonomialUnits

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ]

def DivisorOfMonomialEqUnitMulMonomial : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (π : IdealSheaf Λ K) (U : PointSpace Λ K)
  (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (l : ℕ) (v : Fin l → K'), AlgebraicIndependent K v →
  algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ≠ 0 →
  ∀ R ∈ spec (Algebra.adjoin Λ (((mapToExtensionField (K' := K') c.A : Subalgebra Λ K') : Set K') ∪ Set.range v)),
  algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ nonUnitsIn R →
  ∀ m ∈ R, m ≠ 0 →
    (∃ N : ℕ, (algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) * ∏ j, v j) ^ N / m ∈ R) →
    ∃ (a : Fin c.n → ℕ) (b : Fin l → ℕ) (u : K'), (∀ i, i ∉ c.C.xs → a i = 0) ∧ IsUnitIn R u ∧
      m = u * (∏ i, algebraMap K K' ((c.xA i : c.A) : K) ^ a i) * ∏ j, v j ^ b j

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.LaurentMonomialUnits
