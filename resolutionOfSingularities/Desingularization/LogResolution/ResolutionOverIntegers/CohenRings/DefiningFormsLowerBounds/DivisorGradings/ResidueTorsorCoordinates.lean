import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointDomination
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

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.residueTorsorCoordinate_ne_zero {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (i : Fin (D.j + 1)) : P.torusCoordinate i ≠ 0 :=
  fun h => ((P.ker _).1 h) (isUnitIn_divisorPoint_torsorCoordinates D P i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.residue_torsorCoordinates_inv {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (i : Fin (D.j + 1)) :
    ∃ h : (D.torusCoordinates i)⁻¹ ∈ P.η, P.ρ ⟨_, h⟩ = (P.torusCoordinate i)⁻¹ :=
  exists_inv_mem_and_apply_inv P.ker ⟨D.torusCoordinates i, P.ξη (P.Tξ i)⟩ (residueTorsorCoordinate_ne_zero P i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.torsorCoordinates_mem_preimage {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {Lsub : Subalgebra Λ P.K'}
    (g2 : ∀ i, P.torusCoordinate i ∈ Lsub ∧ (P.torusCoordinate i)⁻¹ ∈ Lsub) (i : Fin (D.j + 1)) :
    D.torusCoordinates i ∈ preimage P.η P.ρ Lsub ∧ (D.torusCoordinates i)⁻¹ ∈ preimage P.η P.ρ Lsub := by
  refine ⟨mem_preimage ⟨D.torusCoordinates i, P.ξη (P.Tξ i)⟩ (g2 i).1, ?_⟩
  obtain ⟨h, hρ⟩ := residue_torsorCoordinates_inv P i
  exact mem_preimage ⟨_, h⟩ (by rw [hρ]; exact (g2 i).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.residue_mem_of_mul_eq {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {R₀ : Subalgebra Λ D.Hp.K} (hle : R₀ ≤ P.η) {Lsub : Subalgebra Λ P.K'}
    (g3 : ∀ a ∈ Lsub, ∀ b ∈ Lsub, IsUnitIn (imageInResidueField P.η P.ρ R₀) b → a * b⁻¹ ∈ Lsub) {z a b : D.Hp.K} (hz : z ∈ P.η)
    (ha : a ∈ preimage P.η P.ρ Lsub) (hb : b ∈ preimage P.η P.ρ Lsub) (hbu : IsUnitIn R₀ b) (hzab : z * b = a) :
    P.ρ ⟨z, hz⟩ ∈ Lsub := by
  obtain ⟨xa, hxa, rfl⟩ := ha
  obtain ⟨xb, hxb, rfl⟩ := hb
  have hu := isUnitIn_imageInResidueField_of_isUnitIn P.ker hle hbu
  have hne : P.ρ xb ≠ 0 := hu.2.1
  have hm : P.ρ ⟨z, hz⟩ * P.ρ xb = P.ρ xa := by
    rw [← map_mul]; congr 1; exact Subtype.ext hzab
  have he : P.ρ ⟨z, hz⟩ = P.ρ xa * (P.ρ xb)⁻¹ := by
    rw [← hm, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [he]
  exact g3 _ hxa _ hxb hu

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
