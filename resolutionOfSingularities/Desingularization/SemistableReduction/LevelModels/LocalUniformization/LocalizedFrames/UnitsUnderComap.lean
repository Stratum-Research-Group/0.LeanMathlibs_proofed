import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RescaledTaylorTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TaylorSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogDerivativeClosureBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.BallPresentationCoeffsIndependent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem isLocalSubalgebra_comap {z : Subalgebra vk.integer K'} (hz : CommutativeAlgebra.IsLocalSubalgebra z) : CommutativeAlgebra.IsLocalSubalgebra (z.comap (i.restrictScalars vk.integer)) := by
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

theorem isUnitIn_of_isUnitIn_map {R : Subalgebra vk.integer K} {x : K} (hx : x ∈ R) (h : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x)) : IsUnitIn R x := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨hx, fun h => h2 (by simp [h]), ?_⟩
  obtain ⟨r, hr, hr'⟩ := Subalgebra.mem_map.1 h3
  have : r = x⁻¹ := i.toRingHom.injective (by simpa [map_inv₀] using hr')
  rwa [← this]

theorem isUnitIn_comap {z : Subalgebra vk.integer K'} {x : K} (h : IsUnitIn z (i x)) : IsUnitIn (z.comap (i.restrictScalars vk.integer)) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
  show i x⁻¹ ∈ z
  rwa [map_inv₀]

theorem isUnitIn_apply_of_isUnitIn_comap {z : Subalgebra vk.integer K'} {x : K} (h : IsUnitIn (z.comap (i.restrictScalars vk.integer)) x) : IsUnitIn z (i x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun h => h2 (i.toRingHom.injective (by simpa using h)), ?_⟩
  have : i x⁻¹ ∈ z := h3
  rwa [map_inv₀] at this

theorem isUnitIn_map {R : Subalgebra vk.integer K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Subalgebra.mem_map.2 ⟨x, h1, rfl⟩, fun h => h2 (i.toRingHom.injective (by simpa using h)), ?_⟩
  rw [← map_inv₀]
  exact Subalgebra.mem_map.2 ⟨x⁻¹, h3, rfl⟩

theorem dominates_comap_of_dominates_map {z : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates z (R.map (i.restrictScalars vk.integer))) :
    Dominates (z.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hx, hnu⟩
  have h1 : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩, fun hu => hnu (isUnitIn_of_isUnitIn_map i hx hu)⟩
  obtain ⟨h2, h3⟩ := h.2 h1
  exact ⟨h2, fun hu => h3 (isUnitIn_apply_of_isUnitIn_comap i hu)⟩

theorem dominates_map_of_dominates_comap {z : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates (z.comap (i.restrictScalars vk.integer)) R) :
    Dominates z (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
    exact h.1 hr
  · rintro x ⟨hx, hnu⟩
    obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
    have h1 : r ∈ nonunitsIn R := ⟨hr, fun hu => hnu (isUnitIn_map i hu)⟩
    obtain ⟨h2, h3⟩ := h.2 h1
    exact ⟨h2, fun hu => h3 (isUnitIn_comap i hu)⟩
end

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.BallPresentationCoeffsIndependent
