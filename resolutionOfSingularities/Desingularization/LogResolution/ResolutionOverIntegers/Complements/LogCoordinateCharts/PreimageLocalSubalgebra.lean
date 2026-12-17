import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k L L' : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L] [Field L'] [Algebra k L']
  [FaithfulSMul k L'] (η : Subalgebra k L) (ρ : η →ₐ[k] L')

def preimage (S : Subalgebra k L') : Subalgebra k L := (S.comap ρ).map η.val

variable {η ρ}

theorem mem_preimage_iff {S : Subalgebra k L'} {z : L} : z ∈ preimage η ρ S ↔ ∃ x : η, ρ x ∈ S ∧ (x : L) = z := by
  simp only [preimage, Subalgebra.mem_map, Subalgebra.mem_comap]; rfl

theorem mem_preimage_of_mem {S : Subalgebra k L'} {x : η} (h : ρ x ∈ S) : (x : L) ∈ preimage η ρ S := mem_preimage_iff.2 ⟨x, h, rfl⟩

theorem mem_of_mem_preimage {S : Subalgebra k L'} {x : η} (h : (x : L) ∈ preimage η ρ S) : ρ x ∈ S := by
  obtain ⟨x', hx', e'⟩ := mem_preimage_iff.1 h
  rwa [show x = x' from Subtype.ext e'.symm]

theorem isUnitIn_of_ne_zero (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {x : η} (h : ρ x ≠ 0) : IsUnitIn η (x : L) := by
  by_contra h'
  exact h ((hker x).2 h')

theorem map_inv_of_isUnitIn {x : η} (hu : IsUnitIn η (x : L)) : ρ ⟨(x : L)⁻¹, hu.2.2⟩ = (ρ x)⁻¹ := by
  have h1 : x * ⟨(x : L)⁻¹, hu.2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hu.2.1)
  have h2 := congrArg ρ h1
  rw [map_mul, map_one] at h2
  exact eq_inv_of_mul_eq_one_right h2

theorem isUnitIn_preimage (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {S : Subalgebra k L'} {x : η} (h : IsUnitIn S (ρ x)) :
    IsUnitIn (preimage η ρ S) (x : L) := by
  have hu := isUnitIn_of_ne_zero hker h.2.1
  refine ⟨mem_preimage_of_mem h.1, hu.2.1, mem_preimage_of_mem (x := ⟨(x : L)⁻¹, hu.2.2⟩) ?_⟩
  rw [map_inv_of_isUnitIn hu]
  exact h.2.2

theorem isLocalSubalgebra_preimage (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {S : Subalgebra k L'} (hS : IsLocalSubalgebra S) :
    IsLocalSubalgebra (preimage η ρ S) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_preimage_iff.1 hz
  rcases hS _ hx with h | h
  · exact Or.inl (isUnitIn_preimage hker h)
  · right
    have : IsUnitIn S (ρ (1 - x)) := by rwa [map_sub, map_one]
    simpa using isUnitIn_preimage hker this

theorem not_isUnitIn_preimage {S : Subalgebra k L'} {x : η} (hx : (x : L) ∈ preimage η ρ S) (hn : ¬ IsUnitIn S (ρ x)) :
    ¬ IsUnitIn (preimage η ρ S) (x : L) := by
  rintro ⟨-, h0, hi⟩
  obtain ⟨y, hyS, hy⟩ := mem_preimage_iff.1 hi
  have hxy : ρ x * ρ y = 1 := by
    rw [← map_mul, show x * y = 1 from Subtype.ext (by simp [hy, mul_inv_cancel₀ h0]), map_one]
  have hx0 : ρ x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  exact hn ⟨mem_of_mem_preimage hx, hx0, by rw [inv_eq_of_mul_eq_one_right hxy]; exact hyS⟩

theorem isUnitIn_of_isUnitIn_map (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {T : Subalgebra k L} (hT : T ≤ η) (hl : IsLocalSubalgebra T)
    (x : η) (hx : (x : L) ∈ T) (hu : IsUnitIn ((T.comap η.val).map ρ) (ρ x)) : IsUnitIn T (x : L) := by
  obtain ⟨y, hyT, hy⟩ := Subalgebra.mem_map.1 hu.2.2
  have hyT' : (y : L) ∈ T := hyT
  have hxy : ρ (x * y) = 1 := by rw [map_mul, hy, mul_inv_cancel₀ hu.2.1]
  by_contra hn
  have hn' : ¬ IsUnitIn T ((x * y : η) : L) := by
    intro h
    have h0 : (x : L) * (y : L) ≠ 0 := h.2.1
    have h2 : ((x : L) * (y : L))⁻¹ ∈ T := h.2.2
    have hy0 : (y : L) ≠ 0 := right_ne_zero_of_mul h0
    refine hn ⟨hx, left_ne_zero_of_mul h0, ?_⟩
    have e : (x : L)⁻¹ = (y : L) * ((x : L) * (y : L))⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
    rw [e]
    exact mul_mem hyT' h2
  have hm : ((x * y : η) : L) ∈ T := mul_mem hx hyT'
  rcases hl _ hm with h | h
  · exact hn' h
  · have h1 : IsUnitIn η ((1 - x * y : η) : L) := by
      have e : ((1 - x * y : η) : L) = 1 - ((x * y : η) : L) := by simp
      rw [e]
      exact ⟨sub_mem (one_mem _) (x * y).2, h.2.1, hT h.2.2⟩
    have h0 : ρ (1 - x * y) = 0 := by rw [map_sub, map_one, hxy, sub_self]
    exact ((hker _).1 h0) h1

theorem dominates_preimage (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {T : Subalgebra k L} {S : Subalgebra k L'}
    (hT : T ≤ η) (hl : IsLocalSubalgebra T) (hS : S = (T.comap η.val).map ρ) : Dominates (preimage η ρ S) T := by
  have hin : ∀ z ∈ T, z ∈ preimage η ρ S := fun z hz =>
    mem_preimage_of_mem (x := ⟨z, hT hz⟩) (by rw [hS]; exact Subalgebra.mem_map.2 ⟨⟨z, hT hz⟩, hz, rfl⟩)
  refine ⟨hin, ?_⟩
  rintro z ⟨hz, hn⟩
  refine ⟨hin z hz, not_isUnitIn_preimage (x := ⟨z, hT hz⟩) (hin z hz) fun hu => hn ?_⟩
  rw [hS] at hu
  exact isUnitIn_of_isUnitIn_map hker hT hl ⟨z, hT hz⟩ hz hu

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
