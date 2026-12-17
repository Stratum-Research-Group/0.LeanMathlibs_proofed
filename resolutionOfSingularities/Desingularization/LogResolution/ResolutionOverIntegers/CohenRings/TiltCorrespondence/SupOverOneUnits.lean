import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousClosureAndOneUnitsSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupOverOneUnitsGeCoeffUntilt (V : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (ξ : WittVector p O), IsDistinguished V ξ → ∀ (J : ℕ) (L : Finset (Fin J → ℤ)) (c : (Fin J → ℤ) → UntiltField V ξ),
    ∀ l ∈ L, ∀ r : ℝ≥0, r < untiltFieldNorm V ξ (c l) → ∃ θ : Fin J → (UntiltField V ξ)ˣ, (∀ k, untiltFieldNorm V ξ ((θ k : UntiltField V ξ) - 1) < 1) ∧
      r < untiltFieldNorm V ξ (∑ l' ∈ L, ((∏ k, θ k ^ l' k : (UntiltField V ξ)ˣ) : UntiltField V ξ) * c l')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupOverOneUnitsGeCoeffFraction (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (J : ℕ) (L : Finset (Fin J → ℤ)) (c : (Fin J → ℤ) → FractionRing O),
    ∀ l ∈ L, ∀ r : ℝ≥0, r < fractionNorm V (c l) → ∃ θ : Fin J → (FractionRing O)ˣ, (∀ k, fractionNorm V ((θ k : FractionRing O) - 1) < 1) ∧
      r < fractionNorm V (∑ l' ∈ L, ((∏ k, θ k ^ l' k : (FractionRing O)ˣ) : FractionRing O) * c l')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
