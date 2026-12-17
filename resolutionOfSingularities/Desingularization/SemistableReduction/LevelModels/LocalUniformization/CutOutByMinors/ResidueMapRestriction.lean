import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.SemistableOfSemistableStratum
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {B ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

def residueMapRestrict (ρ : ξ →ₐ[vk.integer] K') (h : B ≤ ξ) : B →ₐ[vk.integer] K' := ρ.comp (Subalgebra.inclusion h)

theorem residueMapRestrict_apply (h : B ≤ ξ) (b : B) : residueMapRestrict ρ h b = ρ ⟨b, h b.2⟩ := rfl

theorem mem_residueImage_iff (h : B ≤ ξ) {z : K'} : z ∈ residueImage ρ B ↔ ∃ b : B, residueMapRestrict ρ h b = z := by
  unfold residueImage; rw [Subalgebra.mem_map]; constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨Subalgebra.inclusion h b, b.2, rfl⟩

theorem residueMapRestrict_mem_residueImage (h : B ≤ ξ) (b : B) : residueMapRestrict ρ h b ∈ residueImage ρ B := (mem_residueImage_iff h).2 ⟨b, rfl⟩

theorem isUnitIn_residueMapRestrict (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) (hu : IsUnitIn B b) :
    IsUnitIn (residueImage ρ B) (residueMapRestrict ρ h b) := by
  have hb' : (⟨(b : K)⁻¹, hu.2.2⟩ : B) * b = 1 := Subtype.ext (inv_mul_cancel₀ hu.2.1)
  have e : residueMapRestrict ρ h ⟨(b : K)⁻¹, hu.2.2⟩ * residueMapRestrict ρ h b = 1 := by rw [← map_mul, hb', map_one]
  refine ⟨residueMapRestrict_mem_residueImage h b, fun h0 => ?_, ?_⟩
  · rw [h0, mul_zero] at e; exact zero_ne_one e
  · rw [inv_eq_of_mul_eq_one_left e]; exact residueMapRestrict_mem_residueImage h _

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.SemistableOfSemistableStratum
