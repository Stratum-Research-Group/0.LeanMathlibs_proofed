import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealPrincipalAtSnc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AwayChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.away_fg {B : Subalgebra Λ K} (hB : B.FG) (g : K) : (away B g).FG := by
  classical
  obtain ⟨t, ht⟩ := hB
  refine ⟨insert g⁻¹ t, ?_⟩
  apply le_antisymm
  · refine Algebra.adjoin_le fun z hz => ?_
    rw [Finset.coe_insert] at hz
    rcases hz with rfl | hz
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away B _
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B g (ht ▸ Algebra.subset_adjoin hz)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rw [← ht]
      exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    · rintro _ rfl
      exact Algebra.subset_adjoin (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.sum_mem_nonUnitsIn {R : Subalgebra Λ K} (hR : IsLocalSubalgebra R) {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ nonUnitsIn R) : ∑ i ∈ s, f i ∈ nonUnitsIn R := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  rw [← hb.nonU_add hR]
  exact Submodule.sum_mem _ fun i hi => Submodule.subset_span (hf i hi)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isNormalAffineChart_away_of_isSncAt (hRN : RegularLocalSubalgebraIsNormal Λ) {B : Subalgebra Λ K} (hfg : B.FG) (hfr : IsFractionField B) {g : K}
    {π : IdealSheaf Λ K} (hall : ∀ R ∈ spec (away B g), IsSncAt π R) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away B g) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  have hCfg := away_fg hfg g
  have hBC : B ≤ away B g := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B g
  have hCfr : IsFractionField (away B g) := fun z => by
    obtain ⟨a, ha, c, hc, hc0, e⟩ := hfr z
    exact ⟨a, hBC ha, c, hBC hc, hc0, e⟩
  have hCn : IsNoetherianRing (away B g) :=
    have : Algebra.FiniteType Λ (away B g) := (Subalgebra.fg_iff_finiteType _).1 hCfg
    Algebra.FiniteType.isNoetherianRing Λ _
  refine ⟨hCfg, hCfr, fun z hz => hb.mem_local.2 fun R hR => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFrobeniusLiftBase⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.ex (Λ := Λ)
  have hN := isNormal_of_isSncAt hFrobeniusLiftBase hRN hCfr hCn hR (hall R hR)
  have hCR := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR
  exact hN z (hb.normal_val.2 fun O hO hRO => hb.normal_val.1 hz O hO (hCR.trans hRO))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
