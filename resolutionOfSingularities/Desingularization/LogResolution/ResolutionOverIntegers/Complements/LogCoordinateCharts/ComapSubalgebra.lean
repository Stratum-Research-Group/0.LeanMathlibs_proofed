import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormClosureStrictTransform
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} (ρ : ξ →ₐ[Λ] M)

def preimageSubalgebra (R : Subalgebra Λ M) : Subalgebra Λ L := (R.comap ρ).map ξ.val

variable {ρ}

theorem mem_comap {R : Subalgebra Λ M} {x : L} : x ∈ preimageSubalgebra ρ R ↔ ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ R := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem comap_le {R : Subalgebra Λ M} : preimageSubalgebra ρ R ≤ ξ := fun x hx => (mem_comap.1 hx).1

theorem exists_inv_mem_and_map_inv_of_ne_zero (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {x : ξ} (h : ρ x ≠ 0) :
    ∃ hi : (x : L)⁻¹ ∈ ξ, ρ ⟨_, hi⟩ = (ρ x)⁻¹ := by
  have hU : IsUnitIn ξ (x : L) := by
    by_contra hc
    exact h ((hker x).2 hc)
  refine ⟨hU.2.2, ?_⟩
  have hm : ρ x * ρ ⟨_, hU.2.2⟩ = 1 := by
    rw [← map_mul, ← map_one ρ]
    congr 1
    ext
    simp [hU.2.1]
  exact eq_inv_of_mul_eq_one_right hm

theorem isUnitIn_comap (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {R : Subalgebra Λ M} {x : ξ} (hx : IsUnitIn R (ρ x)) :
    IsUnitIn (preimageSubalgebra ρ R) (x : L) := by
  obtain ⟨hi, hρ⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hx.2.1
  refine ⟨mem_comap.2 ⟨x.2, hx.1⟩, fun h0 => hx.2.1 ?_, mem_comap.2 ⟨hi, by rw [hρ]; exact hx.2.2⟩⟩
  have : x = 0 := Subtype.ext h0
  rw [this, map_zero]

theorem isLocalRing_comap (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {R : Subalgebra Λ M} (hR : IsLocalSubalgebra R) :
    IsLocalSubalgebra (preimageSubalgebra ρ R) := by
  intro x hx
  obtain ⟨h, hxR⟩ := mem_comap.1 hx
  rcases hR _ hxR with hu | hu
  · exact Or.inl (isUnitIn_comap hker hu)
  · right
    have he : ρ (1 - ⟨x, h⟩) = 1 - ρ ⟨x, h⟩ := by rw [map_sub, map_one]
    rw [← he] at hu
    simpa using isUnitIn_comap hker hu

theorem le_comap_of_imagePoint_le {A : Subalgebra Λ L} (hA : A ≤ ξ) {R : Subalgebra Λ M} (h : imagePoint ξ ρ A ≤ R) :
    A ≤ preimageSubalgebra ρ R := fun a ha => mem_comap.2 ⟨hA ha, h ⟨⟨a, hA ha⟩, ha, rfl⟩⟩

theorem map_mem_spanIn_image_of_mem_spanIn {R₁ : Subalgebra Λ L} {R : Subalgebra Λ M} (h₁ : R₁ ≤ preimageSubalgebra ρ R) {S : Set L} (hS : S ⊆ ξ)
    {x : L} (hx : x ∈ spanIn R₁ S) :
    ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ spanIn R {z | ∃ y : ξ, (y : L) ∈ S ∧ z = ρ y} := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hS hy, Submodule.subset_span ⟨⟨y, hS hy⟩, hy, rfl⟩⟩
  | zero =>
    refine ⟨ξ.zero_mem, ?_⟩
    have : (⟨0, ξ.zero_mem⟩ : ξ) = 0 := rfl
    rw [this, map_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    refine ⟨ξ.add_mem hy1 hz1, ?_⟩
    have : (⟨y + z, ξ.add_mem hy1 hz1⟩ : ξ) = ⟨y, hy1⟩ + ⟨z, hz1⟩ := rfl
    rw [this, map_add]
    exact Submodule.add_mem _ hy2 hz2
  | smul a y _ hy =>
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨ha1, ha2⟩ := mem_comap.1 (h₁ a.2)
    refine ⟨ξ.mul_mem ha1 hy1, ?_⟩
    have : (⟨a • y, ξ.mul_mem ha1 hy1⟩ : ξ) = ⟨a, ha1⟩ * ⟨y, hy1⟩ := rfl
    rw [this, map_mul]
    have h2 : ρ ⟨a, ha1⟩ * ρ ⟨y, hy1⟩ = (⟨_, ha2⟩ : R) • ρ ⟨y, hy1⟩ := rfl
    rw [h2]
    exact Submodule.smul_mem _ _ hy2

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
