import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AmbientToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def ExistsZariskiChartAway (Λ : Type u) [CommRing Λ] : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (p : ℕ) [Fact p.Prime] (π : IdealSheaf Λ K)
    (U : PointSpace Λ K) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (f : c.A), (f : K) ≠ 0 →
    ∃ (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (e : Fin c.n ≃ Fin c'.n), c'.A = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away c.A (f : K) ∧
      (∀ i, ((c'.xA (e i) : c'.A) : K) = ((c.xA i : c.A) : K)) ∧ (∀ i, e i ∈ c'.C.xs ↔ i ∈ c.C.xs) ∧
      ∀ i, c'.C.α (e i) = c.C.α i

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
