import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CoherentPullbackChart
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

section
variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (η : Subalgebra k K) (ρ : η →ₐ[k] L)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading.map_mem_spanIn_imageInResidueField {R : Subalgebra k K} (hR : R ≤ η) {S : Set K} (hS : S ⊆ η) (x : η)
    (hx : (x : K) ∈ spanIn R S) : ρ x ∈ spanIn (imageInResidueField η ρ R) {z | ∃ y : η, (y : K) ∈ S ∧ ρ y = z} := by
  obtain ⟨x, hxη⟩ := x
  have key : ∀ z (hz : z ∈ Submodule.span R S), ρ ⟨z, spanIn_subset η hR hS hz⟩ ∈
      spanIn (imageInResidueField η ρ R) {z | ∃ y : η, (y : K) ∈ S ∧ ρ y = z} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨⟨x, hS hx⟩, hx, rfl⟩
    | zero =>
      have : (⟨0, spanIn_subset η hR hS (Submodule.zero_mem _)⟩ : η) = 0 := rfl
      rw [this, map_zero]; exact Submodule.zero_mem _
    | add x y hx' hy' hx hy =>
      have : (⟨x + y, spanIn_subset η hR hS (Submodule.add_mem _ hx' hy')⟩ : η) =
          ⟨x, spanIn_subset η hR hS hx'⟩ + ⟨y, spanIn_subset η hR hS hy'⟩ := rfl
      rw [this, map_add]; exact Submodule.add_mem _ hx hy
    | smul a x hx' hx =>
      have e : (⟨a • x, spanIn_subset η hR hS (Submodule.smul_mem _ a hx')⟩ : η) =
          ⟨(a : K), hR a.2⟩ * ⟨x, spanIn_subset η hR hS hx'⟩ := Subtype.ext (by simp [Subalgebra.smul_def])
      rw [e, map_mul]
      have ha : ρ ⟨(a : K), hR a.2⟩ ∈ imageInResidueField η ρ R :=
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField η ρ (x := ⟨(a : K), hR a.2⟩) a.2
      have := Submodule.smul_mem (Submodule.span (imageInResidueField η ρ R) {z | ∃ y : η, (y : K) ∈ S ∧ ρ y = z})
        (⟨_, ha⟩ : imageInResidueField η ρ R) hx
      change _ ∈ Submodule.span _ _
      simpa [Subalgebra.smul_def] using this
  exact key x hx
end

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {s : Fin e → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading.isOpenSubspace_blowupSpace (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (D : DivisorConstructionData.{u} Λ p e t) : IsOpenSubspace D.blowupSpace D.blowupSpace :=
  ⟨subset_rfl, fun _ hR => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hFrobeniusLiftBase).pt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isNormalVariety_blowupSpace hFrobeniusLiftBase hFN D) hR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading.isCoherentIdeal_pullback_and_exists_homogeneous_chart (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (D : DivisorConstructionData.{u} Λ p e t) (hne : D.blowupSpace.Nonempty) :
    IsCoherentIdeal D.blowupSpace (pullback D.Hp.F.X D.Hp.F.π) ∧ ∀ R ∈ D.blowupSpace, ∃ A : Subalgebra Λ D.Hp.K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ D.Hp.F.G.IsHomogeneous A ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ D.blowupSpace ∧ ∃ S : Set D.Hp.K, S ⊆ A ∧ (∀ f ∈ S, f ∈ D.Hp.F.G.pc 0) ∧
        ∀ R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, pullback D.Hp.F.X D.Hp.F.π R' = spanIn R' S := by
  have hN := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hFrobeniusLiftBase hFN) D.Hp.K (D.j + 1) D.Hp.F D.Hp.F.X D.JJ D.Hp.F.var D.Hp.F.inv D.q.1 D.q.2.1
  obtain ⟨F', hX, hG, hπ, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen Λ hFrobeniusLiftBase hFN) D.Hp.K (D.j + 1) D.Hp.F D.blowupSpace D.blowupSpace
    ⟨D.JJ, D.q, rfl⟩ (isOpenSubspace_blowupSpace hFrobeniusLiftBase hFN D) hne hN.2.1
  refine ⟨?_, fun R hR => ?_⟩
  · have := F'.idl; rwa [hX, hπ] at this
  · obtain ⟨A, hA, hAi, hRA, hAV, S, hSA, hS0, hSg⟩ := F'.πdeg0 R (hX ▸ hR)
    rw [hX] at hAV; rw [hG] at hAi hS0; rw [hπ] at hSg
    exact ⟨A, hA, hAi, hRA, hAV, S, hSA, hS0, hSg⟩

variable {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData.{u} Λ p e t} (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorPointData D)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading.imageInResidueField_mem_spec (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) {A R : Subalgebra Λ D.Hp.K} (hR : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hRη : R ≤ P.η) :
    imageInResidueField P.η P.ρ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (imageInResidueField P.η P.ρ A) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hFrobeniusLiftBase
  obtain ⟨hL, hLo⟩ := hb.spec_iff.1 hR
  exact hb.spec_iff.2 ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isLocalSubalgebra_imageInResidueField P.η P.ρ hRη hL,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isLocalizationOf_imageInResidueField P.η P.ρ hRη hLo⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading
