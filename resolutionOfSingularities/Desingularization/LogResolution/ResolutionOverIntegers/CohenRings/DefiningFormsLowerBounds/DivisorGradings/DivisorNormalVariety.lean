import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace DivisorVariety
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {s : Fin e → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.imageInResidueField_mem_spec (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) {A R : Subalgebra Λ D.Hp.K} (hR : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hRη : R ≤ P.η) :
    imageInResidueField P.η P.ρ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (imageInResidueField P.η P.ρ A) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hFrobeniusLiftBase
  obtain ⟨hL, hLo⟩ := hb.spec_iff.1 hR
  exact hb.spec_iff.2 ⟨isLocalSubalgebra_imageInResidueField P.η P.ρ hRη hL, isLocalizationOf_imageInResidueField P.η P.ρ hRη hLo⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.eq_of_dominates_of_mem_divisorSpace (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) : ∀ R ∈ P.divisorSpace, ∀ R' ∈ P.divisorSpace, ∀ O : Subalgebra Λ P.K',
    (∀ x : P.K', x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R → Dominates O R' → R = R' := by
  rintro _ ⟨R₁, h₁, h₁η, rfl, -⟩ _ ⟨R₂, h₂, h₂η, rfl, -⟩ O hO d₁ d₂
  rw [eq_of_dominates_imageInResidueField P.η P.ρ hFrobeniusLiftBase P.ker (isNormalVariety_blowupSpace hFrobeniusLiftBase hFN D) h₁ h₂ h₁η h₂η hO d₁ d₂]

end DivisorVariety

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.divisorIsNormalVariety_of_existsNormalChartInSncLocus (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hJ2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType Λ)
    (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hLoc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ExistsNormalChartInSncLocus Λ p κ red s t φ) : DivisorIsNormalVariety Λ p κ red s t φ := by
  classical
  intro hFrobeniusLiftBase D P
  haveI := hFrobeniusLiftBase.isDomain; haveI := hFrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase; haveI := hFrobeniusLiftBase.charZero
  obtain ⟨⟨s, hsf, -, hsc, hVLeq⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isNormalVariety_blowupSpace hFrobeniusLiftBase hFN D
  let sA : Set (Subalgebra Λ D.Hp.K) := {A | A ∈ s ∧ A ≤ P.η}
  let Bi : Subalgebra Λ D.Hp.K → Subalgebra Λ P.K' := fun A => imageInResidueField P.η P.ρ A
  let T : Subalgebra Λ D.Hp.K → Set P.K' := fun A =>
    {f | f ∈ Bi A ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (Bi A) f) ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (Bi A) f) ⊆ P.divisorSpace}
  have hqc : ∀ A ∈ sA, ∃ T' ⊆ T A, T'.Finite ∧ ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Bi A), (∃ f ∈ T A, IsUnitIn R f) →
      ∃ f ∈ T', IsUnitIn R f := fun A hA =>
    exists_finite_subset_isUnitIn_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isNoetherianRing_imageInResidueField P.η P.ρ (hsc A hA.1).1 hA.2) (fun f hf => hf.1)
  choose! T' hT'T hT'f hT' using hqc
  let fam : Set (Subalgebra Λ P.K') := ⋃ A ∈ sA, (fun f => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (Bi A) f) '' T' A
  have hfamf : fam.Finite :=
    (hsf.subset (fun A (hA : A ∈ sA) => hA.1)).biUnion fun A hA => (hT'f A hA).image _
  have hfam : ∀ C ∈ fam, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart C ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec C ⊆ P.divisorSpace := by
    intro C hC
    obtain ⟨A, hA, f, hf, rfl⟩ := by simpa [fam] using hC
    exact ⟨(hT'T A hA hf).2.1, (hT'T A hA hf).2.2⟩
  have hsub : P.divisorSpace ⊆ ⋃ C ∈ fam, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec C := by
    rintro _ hX
    have hX0 := hX
    obtain ⟨R, hRVL, hRη, rfl, -⟩ := hX
    have hRVL' := hRVL
    rw [hVLeq] at hRVL'
    obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hRVL'
    have hAη : A ≤ P.η := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRA).trans hRη
    have hAsA : A ∈ sA := ⟨hAs, hAη⟩
    have hAVL : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ D.blowupSpace := by
      rw [hVLeq]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) hAs
    have hsp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.imageInResidueField_mem_spec hFrobeniusLiftBase P hRA hRη
    obtain ⟨f, hfB, hfu, hfc, hfX⟩ := hLoc hFrobeniusLiftBase hJ2 hFN D P A (hsc A hAs) hAVL hAη _ hX0 hsp
    obtain ⟨f', hf', hf'u⟩ := hT' A hAsA _ hsp ⟨f, ⟨hfB, hfc, hfX⟩, hfu⟩
    refine Set.mem_iUnion₂.mpr ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (Bi A) f', ?_, ?_⟩
    · simp only [fam, Set.mem_iUnion, Set.mem_image]; exact ⟨A, hAsA, f', hf', rfl⟩
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn (hT'T A hAsA hf').1 hf'u.2.1 hsp hf'u
  refine ⟨⟨fam, hfamf, ?_, fun C hC => (hfam C hC).1, ?_⟩, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.eq_of_dominates_of_mem_divisorSpace hFrobeniusLiftBase hFN P⟩
  · obtain ⟨C, hC, -⟩ := Set.mem_iUnion₂.mp (hsub (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.top_mem_divisorSpace P))
    exact ⟨C, hC⟩
  · exact Set.Subset.antisymm hsub (Set.iUnion₂_subset fun C hC => (hfam C hC).2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
