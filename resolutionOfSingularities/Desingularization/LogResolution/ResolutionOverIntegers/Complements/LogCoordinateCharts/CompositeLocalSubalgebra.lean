import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.BlowupSpaceNormality
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousAwaySubsetAndNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
universe u

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field L'] [Algebra Λ L'] [FaithfulSMul Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem apply_inv {x : η} (hx : IsUnitIn η (x : L)) : ρ ⟨(x : L)⁻¹, hx.2.2⟩ = (ρ x)⁻¹ := by
  have hxy : x * ⟨(x : L)⁻¹, hx.2.2⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hx.2.1])
  have hρ : ρ x * ρ ⟨(x : L)⁻¹, hx.2.2⟩ = 1 := by rw [← map_mul, hxy, map_one]
  exact eq_inv_of_mul_eq_one_right hρ

theorem composite_le (O : Subalgebra Λ L') : composite η ρ O ≤ η := by
  intro z hz
  obtain ⟨x, -, rfl⟩ := (mem_composite η ρ).1 hz
  exact x.2

theorem apply_mem_of_mem_composite {O : Subalgebra Λ L'} {x : η} (h : (x : L) ∈ composite η ρ O) : ρ x ∈ O := by
  obtain ⟨y, hy, hyx⟩ := (mem_composite η ρ).1 h
  have hyx' : y = x := Subtype.ext hyx
  rw [← hyx']
  exact hy
end

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field L'] [Algebra Λ L'] [FaithfulSMul Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem isLocalSubalgebra_composite (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {O : Subalgebra Λ L'} (hO : IsLocalSubalgebra O) :
    IsLocalSubalgebra (composite η ρ O) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_composite η ρ).1 hz
  rcases hO _ hx with h | h
  · exact Or.inl (isUnitIn_composite η ρ hker h)
  · right
    have h' := isUnitIn_composite η ρ hker (x := 1 - x) (by simpa using h)
    simpa using h'
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
