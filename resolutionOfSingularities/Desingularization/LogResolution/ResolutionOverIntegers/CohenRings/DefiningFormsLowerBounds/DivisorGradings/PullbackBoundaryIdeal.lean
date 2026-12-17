import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AwayChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackBoundaryIdeal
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

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.pullbackBoundaryIdeal (D : DivisorConstructionData.{u} Λ p e t) : IdealSheaf Λ D.Hp.K := pullback D.Hp.F.X D.Hp.F.π

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isOpenSubspace_blowupSpace_self (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (D : DivisorConstructionData.{u} Λ p e t) : IsOpenSubspace D.blowupSpace D.blowupSpace :=
  ⟨subset_rfl, fun _ hR => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.exists_chart_mem_spec_subset (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isNormalVariety_blowupSpace hFrobeniusLiftBase hFN D) hR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.blowupSpace_liesOver (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (D : DivisorConstructionData.{u} Λ p e t) : LiesOver D.blowupSpace D.Hp.F.X :=
  ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hFrobeniusLiftBase hFN).var D.Hp.F.var D.q.1).2.1.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isCoherentIdeal_pullbackBoundaryIdeal (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (D : DivisorConstructionData.{u} Λ p e t) : IsCoherentIdeal D.blowupSpace (pullbackBoundaryIdeal D) :=
  ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hFrobeniusLiftBase).pull_idl D.Hp.F.var (isOpenSubspace_blowupSpace_self hFrobeniusLiftBase hFN D) (blowupSpace_liesOver hFrobeniusLiftBase hFN D) D.Hp.F.idl).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.pullbackBoundaryIdeal_subset (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (D : DivisorConstructionData.{u} Λ p e t) {R : Subalgebra Λ D.Hp.K} (hR : R ∈ D.blowupSpace) : pullbackBoundaryIdeal D R ⊆ R :=
  ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hFrobeniusLiftBase).at_pt (isOpenSubspace_blowupSpace_self hFrobeniusLiftBase hFN D) (isCoherentIdeal_pullbackBoundaryIdeal hFrobeniusLiftBase hFN D) hR).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.imageOfSet_finite {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') {S : Set L} (hS : S.Finite) : (imageOfSet η ρ S).Finite :=
  (hS.preimage Subtype.val_injective.injOn).image _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.imageOfSet_subset_imageInResidueField {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') {S : Set L} {R : Subalgebra Λ L} (hS : S ⊆ R) : imageOfSet η ρ S ⊆ imageInResidueField η ρ R := by
  rintro _ ⟨x, hx, rfl⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField η ρ (hS hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.residue_mem_spanIn_imageOfSet {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') {R : Subalgebra Λ L} (hR : R ≤ η) {S : Set L} (hS : S ⊆ R) {x : η}
    (hx : (x : L) ∈ spanIn R S) : ρ x ∈ spanIn (imageInResidueField η ρ R) (imageOfSet η ρ S) := by
  suffices h : ∀ z ∈ spanIn R S, z ∈ R ∧ ∀ hz : z ∈ η, ρ ⟨z, hz⟩ ∈ spanIn (imageInResidueField η ρ R) (imageOfSet η ρ S) from
    (h _ hx).2 x.2
  intro z hz
  unfold spanIn at hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact ⟨hS hz, fun hη => Submodule.subset_span ⟨⟨z, hη⟩, hz, rfl⟩⟩
  | zero => exact ⟨zero_mem R, fun hη => by
      have : (⟨0, hη⟩ : η) = 0 := rfl
      rw [this, map_zero]; exact zero_mem _⟩
  | add a b _ _ iha ihb =>
    refine ⟨add_mem iha.1 ihb.1, fun hη => ?_⟩
    have e : (⟨a + b, hη⟩ : η) = ⟨a, hR iha.1⟩ + ⟨b, hR ihb.1⟩ := rfl
    rw [e, map_add]; exact add_mem (iha.2 _) (ihb.2 _)
  | smul r a _ iha =>
    have hra : r • a = (r : L) * a := rfl
    rw [hra]
    refine ⟨mul_mem r.2 iha.1, fun hη => ?_⟩
    have e : (⟨(r : L) * a, hη⟩ : η) = ⟨(r : L), hR r.2⟩ * ⟨a, hR iha.1⟩ := rfl
    rw [e, map_mul]
    have hr : ρ ⟨(r : L), hR r.2⟩ ∈ imageInResidueField η ρ R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField η ρ r.2
    exact Submodule.smul_mem _ (⟨_, hr⟩ : imageInResidueField η ρ R) (iha.2 _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.le_of_residue_mem_imageInResidueField (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) {RY R₂ : Subalgebra Λ D.Hp.K} (hRY : RY ∈ D.blowupSpace)
    (hR₂ : R₂ ∈ D.blowupSpace) (hRYη : RY ≤ P.η) (hR₂η : R₂ ≤ P.η)
    (hρ : ∀ y : P.η, (y : D.Hp.K) ∈ RY → P.ρ y ∈ imageInResidueField P.η P.ρ R₂) : RY ≤ R₂ := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hFrobeniusLiftBase
  have hW := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isNormalVariety_blowupSpace hFrobeniusLiftBase hFN D
  have hL₂ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.isLocalSubalgebra_of_mem hb hW hR₂
  have hO := isLocalSubalgebra_composite P.η P.ρ P.ker (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isLocalSubalgebra_imageInResidueField P.η P.ρ hR₂η hL₂)
  have d₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.dominates_composite_of_dominates_imageInResidueField P.η P.ρ P.ker hR₂η hL₂ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.dominates_refl _)
  have hYO : RY ≤ composite P.η P.ρ (imageInResidueField P.η P.ρ R₂) := fun r hr =>
    (mem_composite P.η P.ρ).2 ⟨⟨r, hRYη hr⟩, hρ _ hr, rfl⟩
  obtain ⟨AY, -, hRYA, hAYW⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.exists_chart_mem_spec_subset hW hRY
  obtain ⟨R₅, ⟨h5A, d₅⟩, -⟩ := hb.centre hO ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRYA).trans hYO)
  have e : R₅ = R₂ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.eq_of_dominates_common hb hW (hAYW h5A) hR₂ hO d₅ d₂
  rw [e] at h5A
  have hAY2 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec h5A
  intro r hr
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := (hb.spec_iff.1 hRYA).2.2 r hr
  have hcu2 : IsUnitIn R₂ c := by
    by_contra hcon
    exact (d₂.2 ⟨hAY2 hc, hcon⟩).2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hYO hcu)
  rw [div_eq_mul_inv]
  exact mul_mem (hAY2 ha) hcu2.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.boundaryIdeal_imageInResidueField_eq_spanIn (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) {R₂ : Subalgebra Λ D.Hp.K} (hR₂ : R₂ ∈ D.blowupSpace) (hR₂η : R₂ ≤ P.η)
    {S : Set D.Hp.K} (hS : S ⊆ R₂) (hgen : pullbackBoundaryIdeal D R₂ = spanIn R₂ S) :
    P.boundaryIdeal (imageInResidueField P.η P.ρ R₂) = spanIn (imageInResidueField P.η P.ρ R₂) (imageOfSet P.η P.ρ S) := by
  have hi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hFrobeniusLiftBase
  unfold DivisorPointData.boundaryIdeal pullbackAlong spanIn
  refine Set.Subset.antisymm (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_))
    (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_))
  · rintro _ ⟨x, RY, hRY, hRYη, hx, hρ, rfl⟩
    have hle := le_of_residue_mem_imageInResidueField hFrobeniusLiftBase hFN P hRY hR₂ hRYη hR₂η hρ
    have h2 : (x : D.Hp.K) ∈ pullbackBoundaryIdeal D R₂ := by
      rw [hi.gen (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isNormalVariety_blowupSpace hFrobeniusLiftBase hFN D) (isCoherentIdeal_pullbackBoundaryIdeal hFrobeniusLiftBase hFN D) hRY hR₂ hle]
      exact Submodule.subset_span hx
    rw [hgen] at h2
    exact residue_mem_spanIn_imageOfSet P.η P.ρ hR₂η hS h2
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.subset_span ⟨x, R₂, hR₂, hR₂η, ?_, fun y hy => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField P.η P.ρ hy, rfl⟩
    show (x : D.Hp.K) ∈ pullbackBoundaryIdeal D R₂
    rw [hgen]
    exact Submodule.subset_span hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
