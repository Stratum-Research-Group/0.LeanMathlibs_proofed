import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialGradedPieces
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SaturatedMonomialSums
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart (pow_mem_piece zpow_mem_piece prod_mem_piece sum_eq_sum_filter_degree_eq laurentMonomial_mem_piece)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem coordinateMonomial_mem_piece_zero {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K}
    (c : ZariskiChart p π U) (a : Fin c.n → ℤ) : coordinateMonomial (K' := K') c a ∈ X'.F.G.pc 0 := by
  have e : coordinateMonomial (K' := K') c a = algebraMap K K' (∏ i, ((c.xA i : c.A) : K) ^ a i) := by
    unfold coordinateMonomial
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => (map_zpow₀ _ _ _).symm
  rw [e]
  exact X'.deg0 _

theorem chartElement_mul_laurentMonomial_mem_piece {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K}
    (c : ZariskiChart p π U) (s : c.A) (q : (Fin c.n → ℤ) × (Fin l → ℤ)) :
    chartElement (K' := K') c s * laurentMonomial c X'.v q ∈ X'.F.G.pc q.2 := by
  have h := X'.F.G.mul _ _ _ _ (X'.deg0 ((s : c.A) : K))
    (X'.F.G.mul _ _ _ _ (coordinateMonomial_mem_piece_zero X' c q.1) (laurentMonomial_mem_piece X' q.2))
  rw [zero_add, zero_add] at h
  exact h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
