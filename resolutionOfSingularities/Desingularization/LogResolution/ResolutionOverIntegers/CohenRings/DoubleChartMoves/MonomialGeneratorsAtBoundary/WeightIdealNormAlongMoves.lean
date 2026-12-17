import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormConstantAlongMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OpenMoveValuationComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitGradedAtBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.OrbitAdaptedChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem weightIdealNormConstantAlongMoves_of_valuationComparison (hR : HasOpenMoveValuationComparison Λ p κ red s t φ) (hO : ExistsOrbitGradedAtBoundary Λ p κ red s t φ) :
    WeightIdealNormConstantAlongMoves Λ p κ red s t φ := by
  intro hW
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hW (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hW)
  exact weightIdealNormConstantAlongMoves_of_chartAxioms Λ p κ red s t φ hB hV hN hR hO hW

theorem weightIdealNormConstantAlongMoves_of_existsOrbitNaturalChart (hNA : ExistsOrbitAdaptedNaturalChart Λ p κ red s t φ) : WeightIdealNormConstantAlongMoves Λ p κ red s t φ := by
  have hR := hasOpenMoveValuationComparison Λ p κ red s t φ
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousChartData.HomogeneousOrbitCharts.existsOrbitAdaptedChart p κ red s t φ
  exact weightIdealNormConstantAlongMoves_of_valuationComparison Λ p κ red s t φ hR (existsOrbitGradedAtBoundary_of_existsOrbitAdaptedNaturalChart Λ p κ red s t φ hC hNA)

end

theorem weightIdealNormConstantAlongMoves_forall (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]
    (hNA : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), ExistsOrbitAdaptedNaturalChart Λ p κ red s t φ) :
    ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), WeightIdealNormConstantAlongMoves Λ p κ red s t φ :=
  fun p _ κ _ _ red e mt s t φ => weightIdealNormConstantAlongMoves_of_existsOrbitNaturalChart Λ p κ red s t φ (hNA p κ red e mt s t φ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
