import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnitValue
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def toExtensionHom (A : Subalgebra k K) : A →+* K' := (algebraMap K K').comp A.val.toRingHom

theorem transcendental_radiusTorsorUnit {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hr : 0 < r)
    (hT : Transcendental K T) : Transcendental K (radiusTorsorUnit m₁ m₂ r T) := by
  intro hu
  apply hT
  have h : IsAlgebraic K (T ^ r) := by
    rw [← radiusTorsorUnit_mul_algebraMap_div h₁ h₂ (T := T), mul_comm, ← Algebra.smul_def]
    exact hu.smul (m₁ / m₂)
  exact h.of_pow hr

theorem exists_mul_pow_eq_eval₂_of_mem_adjoin {A : Subalgebra k K} {u : K'} (hu : u ≠ 0) {c : K'}
    (hc : c ∈ Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ {u, u⁻¹})) :
    ∃ N : ℕ, ∃ P : Polynomial A, c * u ^ N = P.eval₂ (toExtensionHom A) u := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx | hx
    · obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨0, Polynomial.C ⟨a, ha⟩, by simp [toExtensionHom]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨0, Polynomial.X, by simp⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, 1, by simp [hu]⟩
  | algebraMap r =>
    refine ⟨0, Polynomial.C (algebraMap k A r), ?_⟩
    simp only [pow_zero, mul_one, eval₂_C, toExtensionHom, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k K K']
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨N₁, P₁, h₁⟩ := hx
    obtain ⟨N₂, P₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, P₁ * X ^ N₂ + P₂ * X ^ N₁, ?_⟩
    rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_X_pow, eval₂_X_pow, ← h₁, ← h₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨N₁, P₁, h₁⟩ := hx
    obtain ⟨N₂, P₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, P₁ * P₂, ?_⟩
    rw [eval₂_mul, ← h₁, ← h₂]
    ring

theorem isIntegral_of_mem_normalization {C : Subalgebra k K'} {x : K'} (hx : x ∈ normalization C) : IsIntegral C x := by
  have hle : normalization C ≤ (integralClosure C K').restrictScalars k :=
    Algebra.adjoin_le (fun y hy => hy)
  exact hle hx
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
