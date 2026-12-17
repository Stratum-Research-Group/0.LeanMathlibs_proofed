import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem mem_imagePoint {R : Subalgebra Λ L} {z : L'} :
    z ∈ imagePoint η ρ R ↔ ∃ x : η, (x : L) ∈ R ∧ ρ x = z := by
  simp [imagePoint, Subalgebra.mem_map, Subalgebra.mem_comap]

theorem apply_mem_imagePoint {R : Subalgebra Λ L} {x : η} (hx : (x : L) ∈ R) : ρ x ∈ imagePoint η ρ R :=
  (mem_imagePoint η ρ).2 ⟨x, hx, rfl⟩

theorem imagePoint_mono {R S : Subalgebra Λ L} (h : R ≤ S) : imagePoint η ρ R ≤ imagePoint η ρ S := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_imagePoint η ρ).1 hz
  exact apply_mem_imagePoint η ρ (h hx)

theorem isUnitIn_imagePoint {R : Subalgebra Λ L} (hR : R ≤ η) {x : η} (hx : IsUnitIn R (x : L)) :
    IsUnitIn (imagePoint η ρ R) (ρ x) := by
  obtain ⟨hxR, hx0, hxi⟩ := hx
  let y : η := ⟨(x : L)⁻¹, hR hxi⟩
  have hxy : x * y = 1 := Subtype.ext (by simp [y, mul_inv_cancel₀ hx0])
  have hρ : ρ x * ρ y = 1 := by rw [← map_mul, hxy, map_one]
  refine ⟨apply_mem_imagePoint η ρ hxR, left_ne_zero_of_mul_eq_one hρ, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hρ]
  exact apply_mem_imagePoint η ρ hxi

theorem isLocalSubalgebra_imagePoint {R : Subalgebra Λ L} (hR : R ≤ η) (hL : IsLocalSubalgebra R) : IsLocalSubalgebra (imagePoint η ρ R) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_imagePoint η ρ).1 hz
  rcases hL x hx with h | h
  · exact Or.inl (isUnitIn_imagePoint η ρ hR h)
  · right
    have e : ((1 - x : η) : L) = 1 - (x : L) := by simp
    have := isUnitIn_imagePoint η ρ hR (x := 1 - x) (by rw [e]; exact h)
    simpa using this

theorem isLocalizationOf_imagePoint {A R : Subalgebra Λ L} (hR : R ≤ η) (hA : IsLocalizationOf A R) :
    IsLocalizationOf (imagePoint η ρ A) (imagePoint η ρ R) := by
  refine ⟨imagePoint_mono η ρ hA.1, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_imagePoint η ρ).1 hz
  obtain ⟨a, ha, b, hb, hbu, hxab⟩ := hA.2 x hx
  let a' : η := ⟨a, hR (hA.1 ha)⟩
  let b' : η := ⟨b, hR (hA.1 hb)⟩
  have hb' := isUnitIn_imagePoint η ρ hR (x := b') hbu
  refine ⟨ρ a', apply_mem_imagePoint η ρ ha, ρ b', apply_mem_imagePoint η ρ hb, hb', ?_⟩
  have hxb : x * b' = a' := Subtype.ext (by
    simp only [Subalgebra.coe_mul, a', b']; rw [hxab]; field_simp [hbu.2.1])
  have : ρ x * ρ b' = ρ a' := by rw [← map_mul, hxb]
  rw [← this]; field_simp [hb'.2.1]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
