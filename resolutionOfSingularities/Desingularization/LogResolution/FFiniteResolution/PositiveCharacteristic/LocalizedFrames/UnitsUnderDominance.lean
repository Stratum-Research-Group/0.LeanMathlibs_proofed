import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleRenameTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorCoeffValueBound
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem isLocalSubalgebra_comap {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) : BirationalSubalgebras.IsLocalSubalgebra (z.comap i) := by
  intro x hx
  have hx' : i x ∈ z := hx
  rcases hz (i x) hx' with ⟨-, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨hx, fun h => h2 (by simp [h]), ?_⟩
    show i x⁻¹ ∈ z
    rwa [map_inv₀]
  · right
    refine ⟨?_, fun h => h2 ?_, ?_⟩
    · show i (1 - x) ∈ z
      rwa [map_sub, map_one]
    · rw [← map_one i, ← map_sub, h, map_zero]
    · show i (1 - x)⁻¹ ∈ z
      rwa [map_inv₀, map_sub, map_one]

theorem isUnitIn_of_isUnitIn_map {R : Subalgebra k K} {x : K} (hx : x ∈ R) (h : IsUnitIn (R.map i) (i x)) : IsUnitIn R x := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨hx, fun h => h2 (by simp [h]), ?_⟩
  obtain ⟨r, hr, hr'⟩ := Subalgebra.mem_map.1 h3
  have : r = x⁻¹ := i.toRingHom.injective (by simpa [map_inv₀] using hr')
  rwa [← this]

theorem isUnitIn_comap_of_isUnitIn {z : Subalgebra k K'} {x : K} (h : IsUnitIn z (i x)) : IsUnitIn (z.comap i) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
  show i x⁻¹ ∈ z
  rwa [map_inv₀]

theorem isUnitIn_of_isUnitIn_comap {z : Subalgebra k K'} {x : K} (h : IsUnitIn (z.comap i) x) : IsUnitIn z (i x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun h => h2 (i.toRingHom.injective (by simpa using h)), ?_⟩
  have : i x⁻¹ ∈ z := h3
  rwa [map_inv₀] at this

theorem isUnitIn_map_of_isUnitIn {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map i) (i x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Subalgebra.mem_map.2 ⟨x, h1, rfl⟩, fun h => h2 (i.toRingHom.injective (by simpa using h)), ?_⟩
  rw [← map_inv₀]
  exact Subalgebra.mem_map.2 ⟨x⁻¹, h3, rfl⟩

theorem dominates_comap_of_dominates_map {z : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates z (R.map i)) :
    Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hx, hnu⟩
  have h1 : i x ∈ nonUnitsIn (R.map i) := ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩, fun hu => hnu (isUnitIn_of_isUnitIn_map i hx hu)⟩
  obtain ⟨h2, h3⟩ := h.2 h1
  exact ⟨h2, fun hu => h3 (isUnitIn_of_isUnitIn_comap i hu)⟩

theorem dominates_map_of_dominates_comap {z : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates (z.comap i) R) :
    Dominates z (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
    exact h.1 hr
  · rintro x ⟨hx, hnu⟩
    obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
    have h1 : r ∈ nonUnitsIn R := ⟨hr, fun hu => hnu (isUnitIn_map_of_isUnitIn i hu)⟩
    obtain ⟨h2, h3⟩ := h.2 h1
    exact ⟨h2, fun hu => h3 (isUnitIn_comap_of_isUnitIn i hu)⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
