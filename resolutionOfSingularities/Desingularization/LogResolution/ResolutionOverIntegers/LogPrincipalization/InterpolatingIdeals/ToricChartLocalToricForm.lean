import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.UnitDenominatorFractions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinInverseIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityForFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerFacets
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem inv_mem_laurentMonomials {G : Set K} {a : K} (ha : a ∈ laurentMonomials G) (ha0 : a ≠ 0) : a⁻¹ ∈ laurentMonomials G := by
  rw [← one_div]
  exact div_mem_laurentMonomials (one_mem_laurentMonomials G) ha ha0

theorem zpow_mem_laurentMonomials {G : Set K} {a : K} (ha : a ∈ laurentMonomials G) (ha0 : a ≠ 0) (z : ℤ) : a ^ z ∈ laurentMonomials G := by
  have hpow : ∀ n : ℕ, a ^ n ∈ laurentMonomials G := by
    intro n
    induction n with
    | zero => simpa using one_mem_laurentMonomials G
    | succ n ih =>
      rw [pow_succ]
      exact mul_mem_laurentMonomials ih ha
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using hpow n
  · rw [zpow_neg, zpow_natCast]
    exact inv_mem_laurentMonomials (hpow n) (pow_ne_zero _ ha0)

theorem unitMonomial_mem_laurentMonomials {r : ℕ} (e : Fin r → Kˣ) (q : Fin r → ℤ) : unitMonomial e q ∈ laurentMonomials (Set.range fun i => (e i : K)) := by
  unfold unitMonomial
  rw [Units.coe_prod]
  refine Finset.prod_induction _ (· ∈ laurentMonomials (Set.range fun i => (e i : K))) (fun a b ha hb => mul_mem_laurentMonomials ha hb)
    (one_mem_laurentMonomials _) (fun i _ => ?_)
  rw [Units.val_zpow_eq_zpow_val]
  exact zpow_mem_laurentMonomials (mem_laurentMonomials_of_mem_closure (Submonoid.subset_closure (Set.mem_range_self (f := fun i => (e i : K)) i)))
    (Units.ne_zero _) _

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (m : ℕ) : unitMonomial e (m • a) = unitMonomial e a ^ m := by
  unfold unitMonomial
  rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
  congr 2
  ext i
  simp only [Pi.smul_apply]
  rw [← zpow_natCast, ← zpow_mul, mul_comm]
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
