import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorusCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k L M : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L] [Field M] [Algebra k M]

def preimage (E : Subalgebra k L) (σ : E →ₐ[k] M) (R : Subalgebra k M) : Subalgebra k L := (R.comap σ).map E.val

theorem mem_preimage {E : Subalgebra k L} {σ : E →ₐ[k] M} {R : Subalgebra k M} (x : E) (hx : σ x ∈ R) :
    (x : L) ∈ preimage E σ R := ⟨x, hx, rfl⟩

variable {E : Subalgebra k L} {σ : E →ₐ[k] M}

theorem exists_inv_mem_and_apply_inv (hker : ∀ x : E, σ x = 0 ↔ ¬ IsUnitIn E (x : L)) (x : E) (hx : σ x ≠ 0) :
    ∃ h : (x : L)⁻¹ ∈ E, σ ⟨_, h⟩ = (σ x)⁻¹ := by
  have hu : IsUnitIn E (x : L) := by
    by_contra h
    exact hx ((hker x).2 h)
  refine ⟨hu.2.2, ?_⟩
  have h1 : σ ⟨_, hu.2.2⟩ * σ x = 1 := by
    rw [← map_mul]
    have : (⟨_, hu.2.2⟩ * x : E) = 1 := Subtype.ext (by simp [hu.2.1])
    rw [this, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem isUnitIn_preimage_iff (hker : ∀ x : E, σ x = 0 ↔ ¬ IsUnitIn E (x : L)) {R : Subalgebra k M} (x : E) (hx : σ x ∈ R) :
    IsUnitIn (preimage E σ R) (x : L) ↔ IsUnitIn R (σ x) := by
  constructor
  · rintro ⟨_, hne, ⟨y, hy, hyx⟩⟩
    have hxy : y * x = 1 := Subtype.ext (by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
      have : (y : L) = (x : L)⁻¹ := hyx
      rw [this, inv_mul_cancel₀ hne])
    have h1 : σ y * σ x = 1 := by rw [← map_mul, hxy, map_one]
    have hσ : σ x ≠ 0 := fun h => by
      rw [h, mul_zero] at h1
      exact zero_ne_one h1
    refine ⟨hx, hσ, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left h1]
    exact hy
  · rintro ⟨_, hne, hinv⟩
    obtain ⟨h, hσ⟩ := exists_inv_mem_and_apply_inv hker x hne
    have hx0 : (x : L) ≠ 0 := fun h0 => hne (by
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero])
    refine ⟨mem_preimage x hx, hx0, ?_⟩
    exact mem_preimage ⟨_, h⟩ (by rw [hσ]; exact hinv)

theorem isLocalSubalgebra_preimage (hker : ∀ x : E, σ x = 0 ↔ ¬ IsUnitIn E (x : L)) {R : Subalgebra k M} (hR : IsLocalSubalgebra R) :
    IsLocalSubalgebra (preimage E σ R) := by
  rintro _ ⟨x, hx, rfl⟩
  rcases hR _ hx with h | h
  · left
    exact (isUnitIn_preimage_iff hker x hx).2 h
  · right
    have h1 : σ (1 - x) ∈ R := by
      rw [map_sub, map_one]
      exact h.1
    have := (isUnitIn_preimage_iff hker (1 - x) h1).2 (by rw [map_sub, map_one]; exact h)
    simpa using this

theorem mul_mem_nonUnitsIn {R : Subalgebra k L} {r s : L} (hr : r ∈ nonUnitsIn R) (hs : s ∈ R) : r * s ∈ nonUnitsIn R := by
  refine ⟨R.mul_mem hr.1 hs, fun h => hr.2 ⟨hr.1, fun h0 => h.2.1 (by rw [h0, zero_mul]), ?_⟩⟩
  have hne : r * s ≠ 0 := h.2.1
  have hs0 : s ≠ 0 := right_ne_zero_of_mul hne
  have : r⁻¹ = s * (r * s)⁻¹ := by field_simp [hs0, left_ne_zero_of_mul hne]
  rw [this]
  exact R.mul_mem hs h.2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
