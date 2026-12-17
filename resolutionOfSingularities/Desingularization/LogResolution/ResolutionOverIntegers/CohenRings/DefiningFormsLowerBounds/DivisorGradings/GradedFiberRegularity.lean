import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousBasicOpenNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LocalizationQuotientRegular
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.QuotientByHomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GradedPiece (gradedPiece gradedRingOfIsHomogeneous)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction 
universe u

attribute [local instance] algebraLocalizationAt
attribute [local instance 1100] decidableEqLex

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.gradedFiber_isRegular (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] :
    QuotientByHomogeneousPartIsRegular Λ := by
  intro K _ _ _ n G B hfg _ hInv q q0 hq hq0 hle hhom hsum
  letI : GradedRing (gradedPiece G B) := gradedRingOfIsHomogeneous G hInv
  haveI : IsNoetherianRing B := by
    haveI : Algebra.FiniteType Λ B := (Subalgebra.fg_iff_finiteType B).1 hfg
    exact Algebra.FiniteType.isNoetherianRing Λ B
  have hP : q0.IsHomogeneous (gradedPiece G B) := isHomogeneous_of_sum_mem G q0 hsum
  have hPiecesMem : ∀ a : B, (∀ l, (decompose (gradedPiece G B) a l : B) ∈ q) → a ∈ q0 := by
    classical
    intro a ha
    rw [← DirectSum.sum_support_decompose (gradedPiece G B) a]
    exact Ideal.sum_mem _ fun l _ => hhom _ ⟨ofLex l, (decompose (gradedPiece G B) a l).2⟩ (ha l)
  have h1 := isRegularLocalRing_localization_quotient_of_isHomogeneous (𝒜 := gradedPiece G B) q0 q hle hP hPiecesMem
  exact isRegularLocalRing_localizationAt_quotient_of_isRegularLocalRing q0 q hle h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
