import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DominatingPreimagePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k L M : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L] [Field M] [Algebra k M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.mem_imageInResidueField {η : Subalgebra k L} {ρ : η →ₐ[k] M} {R₀ : Subalgebra k L} {y : M} :
    y ∈ imageInResidueField η ρ R₀ ↔ ∃ z : η, (z : L) ∈ R₀ ∧ ρ z = y := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

section
variable {η : Subalgebra k L} {ρ : η →ₐ[k] M} (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L))
include hker

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.isUnitIn_imageInResidueField_of_isUnitIn {R₀ : Subalgebra k L} (hle : R₀ ≤ η) {r : L} (hr : IsUnitIn R₀ r) :
    IsUnitIn (imageInResidueField η ρ R₀) (ρ ⟨r, hle hr.1⟩) := by
  have hne : ρ ⟨r, hle hr.1⟩ ≠ 0 := fun h => ((hker _).1 h) (isUnitIn_of_le hle hr)
  obtain ⟨h, hσ⟩ := exists_inv_mem_and_apply_inv hker ⟨r, hle hr.1⟩ hne
  refine ⟨mem_imageInResidueField.2 ⟨_, hr.1, rfl⟩, hne, ?_⟩
  rw [← hσ]
  exact mem_imageInResidueField.2 ⟨_, hr.2.2, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.isLocalSubalgebra_imageInResidueField {R₀ : Subalgebra k L} (hR₀ : IsLocalSubalgebra R₀) (hle : R₀ ≤ η) : IsLocalSubalgebra (imageInResidueField η ρ R₀) := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_imageInResidueField.1 hy
  rcases hR₀ _ hz with h | h
  · left
    exact isUnitIn_imageInResidueField_of_isUnitIn hker hle h
  · right
    have := isUnitIn_imageInResidueField_of_isUnitIn hker hle h
    have e : ρ ⟨1 - (z : L), hle h.1⟩ = 1 - ρ z := by
      rw [← map_one ρ, ← map_sub]
      rfl
    rwa [e] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.not_isUnitIn_imageInResidueField {R₀ : Subalgebra k L} (hR₀ : IsLocalSubalgebra R₀) (hle : R₀ ≤ η) {r : L} (hr : r ∈ R₀)
    (hn : ¬ IsUnitIn R₀ r) : ¬ IsUnitIn (imageInResidueField η ρ R₀) (ρ ⟨r, hle hr⟩) := by
  rintro ⟨_, hne, hinv⟩
  obtain ⟨s, hs, hss⟩ := mem_imageInResidueField.1 hinv
  have h1 : ρ (⟨r, hle hr⟩ * s) = 1 := by rw [map_mul, hss, mul_inv_cancel₀ hne]
  have hrs : r * (s : L) ∈ nonUnitsIn R₀ := mul_mem_nonUnitsIn ⟨hr, hn⟩ hs
  have h0 : ρ (1 - ⟨r, hle hr⟩ * s) = 0 := by rw [map_sub, map_one, h1, sub_self]
  have hu : IsUnitIn R₀ (1 - r * (s : L)) := by
    rcases hR₀ _ hrs.1 with h | h
    · exact absurd h hrs.2
    · exact h
  exact ((hker _).1 h0) (isUnitIn_of_le hle hu)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.dominates_preimage_imageInResidueField {R₀ : Subalgebra k L} (hR₀ : IsLocalSubalgebra R₀) (hle : R₀ ≤ η) :
    Dominates (preimage η ρ (imageInResidueField η ρ R₀)) R₀ := by
  refine ⟨fun r hr => mem_preimage ⟨r, hle hr⟩ (mem_imageInResidueField.2 ⟨_, hr, rfl⟩), fun r hr => ?_⟩
  have hm : ρ ⟨r, hle hr.1⟩ ∈ imageInResidueField η ρ R₀ := mem_imageInResidueField.2 ⟨_, hr.1, rfl⟩
  refine ⟨mem_preimage ⟨r, hle hr.1⟩ hm, fun h => ?_⟩
  exact not_isUnitIn_imageInResidueField hker hR₀ hle hr.1 hr.2 ((isUnitIn_preimage_iff hker ⟨r, hle hr.1⟩ hm).1 h)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
