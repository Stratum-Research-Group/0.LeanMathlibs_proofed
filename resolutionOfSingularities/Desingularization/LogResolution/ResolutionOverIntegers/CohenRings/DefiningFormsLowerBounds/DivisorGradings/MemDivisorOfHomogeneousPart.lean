import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousBasicOpenNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AwayChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealPrincipalAtSnc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousChartCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealImageSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.HomogeneousPullback.isHomogeneousIdeal_pullback_blowupSpace {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]
    (D : DivisorConstructionData.{u} Λ p e t) (hne : D.blowupSpace.Nonempty) :
    D.Hp.F.G.IsHomogeneousIdeal D.blowupSpace (pullback D.Hp.F.X D.Hp.F.π) := by
  have hN := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupIsVariety Λ) D.Hp.K (D.j + 1) D.Hp.F D.Hp.F.X D.JJ D.Hp.F.var D.Hp.F.inv D.q.1 D.q.2.1
  obtain ⟨F', hX, hG, hπ, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.frameOfHomogeneousOpen Λ) D.Hp.K (D.j + 1) D.Hp.F D.blowupSpace D.blowupSpace
    ⟨D.JJ, D.q, rfl⟩ ⟨subset_rfl, fun _ hR => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).pt hN.1 hR⟩ hne hN.2.1
  have h := F'.πinv
  rw [hX, hG, hπ] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.memDivisorOfHomogeneousPart_of (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsDomain Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hS : StrictNormalCrossingsOfHomogeneousPart Λ) : MemDivisorOfHomogeneousPart Λ p κ red s t φ := by
  classical
  intro hmb
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hmb; haveI := hmb.charZero
  intro D P A hAc hAinv hAVL hAη q q0 hq hq0 hq0q hhomq hhom0 hX0
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  obtain ⟨G', hG'⟩ := existsDivisorGrading Λ p κ red _ _ _ hmb D P
  have hBinv : G'.IsHomogeneous (imageInResidueField P.η P.ρ A) :=
    DivisorGrading.isHomogeneous_imageInResidueField D.Hp.F.G P.η P.ρ G' (fun m => hG' m) hAη hAinv
  have hne : D.blowupSpace.Nonempty := ⟨P.η, P.ηmem⟩
  obtain ⟨hIdl, -⟩ := DivisorGrading.isCoherentIdeal_pullback_and_exists_homogeneous_chart hmb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.finiteNormalization_of_frobeniusLiftBase hmb) D hne
  obtain ⟨S, hSf, ⟨hSA, hSg⟩, hShom, -, -⟩ :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).inv_fin hIdl (HomogeneousPullback.isHomogeneousIdeal_pullback_blowupSpace D hne) hAc hAinv hAVL
  have hGen : IsGeneratedOn (imageInResidueField P.η P.ρ A) P.boundaryIdeal (imageOfSet P.η P.ρ S) := by
    refine ⟨imageOfSet_subset_imageInResidueField P.η P.ρ hSA, fun R'' hR'' => ?_⟩
    obtain ⟨R₂, hR₂A, hR₂η, rfl⟩ := exists_mem_spec_imageInResidueField_eq P.η P.ρ hmb P.ker hAη hR''
    exact boundaryIdeal_imageInResidueField_eq_spanIn hmb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.finiteNormalization_of_frobeniusLiftBase hmb) P (hAVL hR₂A) hR₂η (fun s hs => (hb.spec_iff.1 hR₂A).2.1 (hSA hs)) (hSg R₂ hR₂A)
  have hS'hom : ∀ f ∈ imageOfSet P.η P.ρ S, IsHomogeneous G' f := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, hl⟩ := hShom _ hx
    exact ⟨l, by rw [hG' l]; exact Submodule.mem_map.2 ⟨x, hl, rfl⟩⟩
  obtain ⟨-, -, -, -, hs0⟩ := hX0
  have hsq := hS P.K' (D.j + 1) G' (imageInResidueField P.η P.ρ A) P.boundaryIdeal (imageOfSet P.η P.ρ S) (imageInResidueField_fg P.η P.ρ hAc.1 hAη)
    (isFractionField_imageInResidueField hmb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.finiteNormalization_of_frobeniusLiftBase hmb) P hAVL hAη) hBinv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.imageOfSet_finite P.η P.ρ hSf) hGen hS'hom q q0 hq hq0 hq0q
    (fun x ⟨l, hl⟩ hx => hhomq x ⟨l, by rw [← hG' l]; exact hl⟩ hx)
    (fun s c hc hsum l hl => hhom0 s c (fun m hm => by rw [← hG' m]; exact hc m hm) hsum l hl) hs0
  have hRq : localizationAt (imageInResidueField P.η P.ρ A) q ∈ spec (imageInResidueField P.η P.ρ A) := ⟨q, hq, rfl⟩
  obtain ⟨R₂, hR₂A, hR₂η, hR₂eq⟩ := exists_mem_spec_imageInResidueField_eq P.η P.ρ hmb P.ker hAη hRq
  exact ⟨R₂, hAVL hR₂A, hR₂η, hR₂eq.symm, hsq⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
