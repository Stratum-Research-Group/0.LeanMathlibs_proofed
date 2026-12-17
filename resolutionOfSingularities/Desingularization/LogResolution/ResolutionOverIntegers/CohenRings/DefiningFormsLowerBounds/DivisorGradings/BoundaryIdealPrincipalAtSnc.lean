import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AwayChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SncAtRegularSystemOfParameters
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

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {s : Fin e → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.imageOfSet_singleton {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') {g : L} (hg : g ∈ η) : imageOfSet η ρ {g} = {ρ ⟨g, hg⟩} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxg : x = ⟨g, hg⟩ := Subtype.ext hx
    rw [hxg]
    rfl
  · rintro rfl
    exact ⟨⟨g, hg⟩, rfl, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.exists_boundaryIdeal_imageInResidueField_eq_span_singleton (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) {R₂ : Subalgebra Λ D.Hp.K} (hR₂ : R₂ ∈ D.blowupSpace) (hR₂η : R₂ ≤ P.η) :
    ∃ g, P.boundaryIdeal (imageInResidueField P.η P.ρ R₂) = spanIn (imageInResidueField P.η P.ρ R₂) {g} := by
  obtain ⟨-, g, hg⟩ := D.snc R₂ hR₂
  have hgR : g ∈ R₂ := pullbackBoundaryIdeal_subset hFrobeniusLiftBase hFN D hR₂ (show g ∈ pullbackBoundaryIdeal D R₂ by
    show g ∈ pullback D.Hp.F.X D.Hp.F.π R₂
    rw [hg]
    exact Submodule.subset_span rfl)
  refine ⟨P.ρ ⟨g, hR₂η hgR⟩, ?_⟩
  rw [boundaryIdeal_imageInResidueField_eq_spanIn hFrobeniusLiftBase hFN P hR₂ hR₂η (S := {g}) (Set.singleton_subset_iff.2 hgR) hg, imageOfSet_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.residueChar_mem_boundaryIdeal_imageInResidueField (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) {R₂ : Subalgebra Λ D.Hp.K} (hR₂ : R₂ ∈ D.blowupSpace)
    (hR₂η : R₂ ≤ P.η) : ((D.Hp.F.p : ℕ) : P.K') ∈ P.boundaryIdeal (imageInResidueField P.η P.ρ R₂) := by
  obtain ⟨R0, hR0, hd⟩ := blowupSpace_liesOver hFrobeniusLiftBase hFN D R₂ hR₂
  let x : P.η := ⟨((D.Hp.F.p : ℕ) : D.Hp.K), natCast_mem _ _⟩
  have hx : (x : D.Hp.K) ∈ pullback D.Hp.F.X D.Hp.F.π R₂ :=
    Submodule.subset_span ⟨R0, hR0, hd, D.Hp.F.pπ R0 hR0⟩
  have hρx : P.ρ x = ((D.Hp.F.p : ℕ) : P.K') := by
    have hxe : x = ((D.Hp.F.p : ℕ) : P.η) := Subtype.ext (by simp [x])
    rw [hxe, map_natCast]
  exact Submodule.subset_span ⟨x, R₂, hR₂, hR₂η, hx, fun y hy => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField P.η P.ρ hy, hρx.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.imageInResidueField_mem_divisorSpace_of_isSncAt (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) {R₂ : Subalgebra Λ D.Hp.K} (hR₂ : R₂ ∈ D.blowupSpace) (hR₂η : R₂ ≤ P.η)
    (hs : IsSncAt P.boundaryIdeal (imageInResidueField P.η P.ρ R₂)) : imageInResidueField P.η P.ρ R₂ ∈ P.divisorSpace :=
  ⟨R₂, hR₂, hR₂η, rfl, hs, exists_boundaryIdeal_imageInResidueField_eq_span_singleton hFrobeniusLiftBase hFN P hR₂ hR₂η⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
