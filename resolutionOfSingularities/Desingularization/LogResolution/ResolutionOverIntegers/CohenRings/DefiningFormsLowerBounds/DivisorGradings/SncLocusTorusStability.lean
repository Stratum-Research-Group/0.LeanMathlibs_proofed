import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GradedRingOfHomogeneous
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousBasicOpenNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AwayChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.sncLocusTorusStable_of_homogeneousBasicOpenNeighborhoods (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType Λ) (hH : HomogeneousBasicOpenNeighborhoods Λ p κ red s t φ) : SncLocusTorusStable Λ p κ red s t φ := by
  classical
  intro hmb
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hmb
  haveI := hmb.isDomain
  haveI := hmb.isNoetherianRing_of_frobeniusLiftBase
  haveI := hmb.charZero
  intro D P A hAc hAinv hAVL hAη s a hs hD l hl hne R' hR'
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  obtain ⟨G', hG'⟩ := existsDivisorGrading Λ p κ red _ _ _ hmb D P
  have hBinv : G'.IsHomogeneous (imageInResidueField P.η P.ρ A) :=
    DivisorGrading.isHomogeneous_imageInResidueField D.Hp.F.G P.η P.ρ G' (fun m => hG' m) hAη hAinv
  have hal : P.ρ (a l) ∈ imageInResidueField P.η P.ρ A := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField P.η P.ρ (hs l hl).1
  obtain ⟨hR'B, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hmb hal hne hR'
  have hBR' : imageInResidueField P.η P.ρ A ≤ R' := (hb.spec_iff.1 hR'B).2.1
  obtain ⟨q, hq, hqiff, -, -⟩ := hb.atPrime hBR' hR'B
  obtain ⟨q0, hq0, hq0q, hhomq, hhom0⟩ := GradedPiece.exists_homogeneous_prime_le G' hBinv q hq
  let c : (Fin (D.j + 1) → ℤ) → imageInResidueField P.η P.ρ A := fun m =>
    if hm : m ∈ s then ⟨P.ρ (a m), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField P.η P.ρ (hs m hm).1⟩ else 0
  have hcv : ∀ m ∈ s, ((c m : imageInResidueField P.η P.ρ A) : P.K') = P.ρ (a m) := fun m hm => by simp [c, hm]
  have hchom : ∀ m ∈ s, ((c m : imageInResidueField P.η P.ρ A) : P.K') ∈ G'.pc m := fun m hm => by
    rw [hcv m hm, hG' m]
    exact Submodule.mem_map.2 ⟨a m, (hs m hm).2, rfl⟩
  have hgB : P.ρ (∑ m ∈ s, a m) ∈ imageInResidueField P.η P.ρ A := by
    rw [map_sum]
    exact Subalgebra.sum_mem _ fun m hm => hcv m hm ▸ (c m).2
  have hsum : (∑ m ∈ s, c m) = ⟨P.ρ (∑ m ∈ s, a m), hgB⟩ := by
    apply Subtype.ext
    show ((∑ m ∈ s, c m : imageInResidueField P.η P.ρ A) : P.K') = P.ρ (∑ m ∈ s, a m)
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun m hm => hcv m hm
  have hg0 : (⟨P.ρ (∑ m ∈ s, a m), hgB⟩ : imageInResidueField P.η P.ρ A) ∉ q0 := by
    intro hmem
    rw [← hsum] at hmem
    have h1 := hq0q (hhom0 s c hchom hmem l hl)
    rw [hqiff] at h1
    exact h1 (by rw [hcv l hl]; exact hu)
  have hR0 : localizationAt (imageInResidueField P.η P.ρ A) q0 ∈ spec (imageInResidueField P.η P.ρ A) := ⟨q0, hq0, rfl⟩
  have hR0X : localizationAt (imageInResidueField P.η P.ρ A) q0 ∈ P.divisorSpace :=
    hD (HomogeneousDecomposition.mem_spec_away_of_isUnitIn hb hR0 ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq0 _).2 hg0))
  obtain ⟨h, hhB, ⟨m, hm⟩, hhu, hhX⟩ := hH hmb hJ D P A hAc hAinv hAVL hAη _ hR0X hR0
  have hnq : (⟨h, hhB⟩ : imageInResidueField P.η P.ρ A) ∉ q := fun hq' =>
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq0 ⟨h, hhB⟩).1 hhu (hhomq _ ⟨m, by rw [hG' m]; exact hm⟩ hq')
  have hR'u : IsUnitIn R' h := by
    by_contra hcon
    exact hnq ((hqiff _).2 hcon)
  exact hhX (HomogeneousDecomposition.mem_spec_away_of_isUnitIn hb hR'B hR'u)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
