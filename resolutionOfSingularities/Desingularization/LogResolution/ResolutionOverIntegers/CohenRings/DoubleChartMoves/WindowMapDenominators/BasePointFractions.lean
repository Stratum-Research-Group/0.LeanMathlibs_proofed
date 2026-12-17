import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BoundaryDenominatorFractions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominator
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

universe u

namespace basefrac
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions

end basefrac

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.basePointFractionsWithUnitDenominator_of_separatedDominatedUnique {k : Type u} [CommRing k] (hS : SeparatedDominatedUnique k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.BasePointFractionsWithUnitDenominator k := by
  intro K K' _ _ _ _ _ _ p _ F₀ l X' cB R R0 hloc hcB hR0 hdom
  have := isLocalRing_of_isUnitIn_add hloc
  obtain ⟨A', -, hA'X, Q, hQ, rfl⟩ := hR0
  set generatedSubalgebra := Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) with hA0
  have hR0R := hdom.1
  have hA'R : ∀ a ∈ A', algebraMap K K' a ∈ R := fun a ha =>
    hR0R (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))))
  have hvR : ∀ i, X'.v i ∈ R := fun i =>
    hR0R (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  have hA0R : generatedSubalgebra ≤ R := by
    rw [hA0, Algebra.adjoin_le_iff]
    rintro x (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact hcB a ha
    · exact hvR i
  have heq : localizationAt A' (comapMaximalIdeal A' R hA'R) = localizationAt cB.A (comapMaximalIdeal cB.A R hcB) :=
    hS K F₀.X (comapBase (K := K) R) _ _ F₀.var (comapBase_isUnitIn_or_of_isUnitIn_add hloc)
      (hA'X ⟨_, comapMaximalIdeal_isPrime A' R hA'R, rfl⟩) (cB.sub ⟨_, comapMaximalIdeal_isPrime cB.A R hcB, rfl⟩)
      (dominates_localizationAt_comapMaximalIdeal A' R hA'R) (dominates_localizationAt_comapMaximalIdeal cB.A R hcB)
  have hA'D : ∀ a ∈ A', algebraMap K K' a ∈ fractionsWithDenominatorIn (generatedSubalgebra : Set K') {y | IsUnitIn R y} := by
    intro a ha
    have h1 : a ∈ localizationAt cB.A (comapMaximalIdeal cB.A R hcB) := heq ▸ Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt A' _ ha
    obtain ⟨α, τ, hτ, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff (comapMaximalIdeal_isPrime cB.A R hcB)).1 h1
    refine ⟨algebraMap K K' α, Algebra.subset_adjoin (Or.inl ⟨α, α.2, rfl⟩),
      algebraMap K K' τ, Algebra.subset_adjoin (Or.inl ⟨τ, τ.2, rfl⟩), not_mem_comapMaximalIdeal_iff.1 hτ, ?_⟩
    rw [e, map_div₀]
  have hA0'D : ∀ x ∈ Algebra.adjoin k (((mapToExtensionField (K' := K') A' : Subalgebra k K') : Set K') ∪ Set.range X'.v), x ∈ fractionsWithDenominatorIn (generatedSubalgebra : Set K') {y | IsUnitIn R y} := by
    apply mem_fractionsWithDenominatorIn_of_mem_adjoin hA0R
    rintro x (hx | ⟨i, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hA'D a ha
    · exact mem_fractionsWithDenominatorIn_of_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff hQ).1 hx
  have hbU : IsUnitIn R (b : K') := by
    obtain ⟨h1, h2, h3⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_localizationAt hb
    exact ⟨hR0R h1, h2, hR0R h3⟩
  rw [div_eq_mul_inv]
  exact mul_mem_fractionsWithDenominatorIn hA0R (hA0'D _ a.2) (inv_mem_fractionsWithDenominatorIn hA0R (hA0'D _ b.2) hbU)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.basePointFractionsWithUnitDenominator {k : Type u} [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.BasePointFractionsWithUnitDenominator k := basePointFractionsWithUnitDenominator_of_separatedDominatedUnique BaseFractions.separatedDominatedUnique

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
