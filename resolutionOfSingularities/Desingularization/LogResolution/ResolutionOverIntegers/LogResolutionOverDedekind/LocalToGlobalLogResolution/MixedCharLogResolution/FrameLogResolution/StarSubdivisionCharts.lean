import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogRegularityUnderDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
universe u

def IsStarSubdivisionChartOver {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (πb : IdealSheaf k K) (V : PointSpace k K)
    (η : Subalgebra k K) (w : components V (πb) η → ℚ) (N : ℕ) (R R' : Subalgebra k K) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular (πb) R' ∧
  (∀ m' ∈ boundaryMonoid (πb) R', ∃ m₁ ∈ boundaryMonoid (πb) R, ∃ m₂ ∈ boundaryMonoid (πb) R, IsUnitIn R' (m' * m₂ / m₁)) ∧
  ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (πb) ρ ∧
    ¬ (components V (πb) η ⊆ components V (πb) ρ) ∧
    ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
      components (normalizedBlowup V (starIdeal V (πb) η w N)) (πb) R' = insert ξ' (components V (πb) ρ) ∧
      ∀ m ∈ boundaryMonoid (πb) R, (c : ℚ) * (ord (πb) ξ' m : ℚ) = weightedOrderSum V (πb) η w m

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (πb) η → ℚ}

theorem one_mem_starIdeal_of_not_le (hGS : StarSubdivisionSetting T πb V η) (N : ℕ) : ∀ R ∈ V, ¬ R ≤ η → (1 : K) ∈ starIdeal V πb η w N R := by
  intro R _ h
  rw [starIdeal_of_not_le (hGS.sub _) h]
  exact R.one_mem

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
