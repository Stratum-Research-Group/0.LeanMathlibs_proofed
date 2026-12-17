import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ValuationSubalgebraCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem openMovePreservesTubeAndCenter_of_normalizedBlowupIsVariety (hnv : NormalizedBlowupIsVariety Λ) : OpenMovePreservesTubeAndCenter Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N j X' V _ O _ _ _ Vp _ hcy hstd P Q hP hM
  obtain ⟨-, -, hEq, W, hWm, hVW⟩ := hstd
  obtain ⟨R₀, hR₀, hsame, -⟩ := hEq.2 P hP Q hM
  have hWv : IsNormalVariety W := by
    obtain ⟨J, hJ, rfl⟩ := hWm
    exact (hnv K' (j + 1) X'.F X'.F.X J X'.F.var X'.F.inv hJ.1 hJ.2.1).1
  have hQX := hM.2.1
  refine ⟨⟨hQX.1, hQX.2.1, ⟨R₀, hR₀, hsame.2.1⟩, hQX.2.2.2⟩, fun R hR hc => ?_⟩
  obtain rfl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.isCenter_unique hcy hWv Q (hVW.1 hR) (hVW.1 hR₀) hc hsame.2.1
  exact hsame.1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
