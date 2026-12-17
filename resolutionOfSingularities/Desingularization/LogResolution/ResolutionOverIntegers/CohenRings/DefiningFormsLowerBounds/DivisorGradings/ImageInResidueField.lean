import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.mem_imageInResidueField_iff {R : Subalgebra Λ L} {z : L'} :
    z ∈ imageInResidueField η ρ R ↔ ∃ x : η, (x : L) ∈ R ∧ ρ x = z := by
  simp [imageInResidueField, Subalgebra.mem_map, Subalgebra.mem_comap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField {R : Subalgebra Λ L} {x : η} (hx : (x : L) ∈ R) : ρ x ∈ imageInResidueField η ρ R :=
  (mem_imageInResidueField_iff η ρ).2 ⟨x, hx, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.imageInResidueField_mono {R S : Subalgebra Λ L} (h : R ≤ S) : imageInResidueField η ρ R ≤ imageInResidueField η ρ S := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_imageInResidueField_iff η ρ).1 hz
  exact residue_mem_imageInResidueField η ρ (h hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isUnitIn_imageInResidueField {R : Subalgebra Λ L} (hR : R ≤ η) {x : η} (hx : IsUnitIn R (x : L)) :
    IsUnitIn (imageInResidueField η ρ R) (ρ x) := by
  obtain ⟨hxR, hx0, hxi⟩ := hx
  let y : η := ⟨(x : L)⁻¹, hR hxi⟩
  have hxy : x * y = 1 := Subtype.ext (by simp [y, mul_inv_cancel₀ hx0])
  have hρ : ρ x * ρ y = 1 := by rw [← map_mul, hxy, map_one]
  refine ⟨residue_mem_imageInResidueField η ρ hxR, left_ne_zero_of_mul_eq_one hρ, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hρ]
  exact residue_mem_imageInResidueField η ρ hxi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isLocalSubalgebra_imageInResidueField {R : Subalgebra Λ L} (hR : R ≤ η) (hL : IsLocalSubalgebra R) : IsLocalSubalgebra (imageInResidueField η ρ R) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_imageInResidueField_iff η ρ).1 hz
  rcases hL x hx with h | h
  · exact Or.inl (isUnitIn_imageInResidueField η ρ hR h)
  · right
    have e : ((1 - x : η) : L) = 1 - (x : L) := by simp
    have := isUnitIn_imageInResidueField η ρ hR (x := 1 - x) (by rw [e]; exact h)
    simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isLocalizationOf_imageInResidueField {A R : Subalgebra Λ L} (hR : R ≤ η) (hA : IsLocalizationOf A R) :
    IsLocalizationOf (imageInResidueField η ρ A) (imageInResidueField η ρ R) := by
  refine ⟨imageInResidueField_mono η ρ hA.1, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_imageInResidueField_iff η ρ).1 hz
  obtain ⟨a, ha, b, hb, hbu, hxab⟩ := hA.2 x hx
  let a' : η := ⟨a, hR (hA.1 ha)⟩
  let b' : η := ⟨b, hR (hA.1 hb)⟩
  have hb' := isUnitIn_imageInResidueField η ρ hR (x := b') hbu
  refine ⟨ρ a', residue_mem_imageInResidueField η ρ ha, ρ b', residue_mem_imageInResidueField η ρ hb, hb', ?_⟩
  have hxb : x * b' = a' := Subtype.ext (by
    simp only [Subalgebra.coe_mul, a', b']; rw [hxab]; field_simp [hbu.2.1])
  have : ρ x * ρ b' = ρ a' := by rw [← map_mul, hxb]
  rw [← this]; field_simp [hb'.2.1]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
