import Desingularization.WeakFactorization.Fans.CobordismSlice.SliceFan
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} {a : ℚ}

noncomputable def sliceFunction (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) (a : ℚ) (z : Fin m → ℚ) : ℚ :=
  if h : ∃ x ∈ fiberMaxLocus S F a, projRat x = z then heightShiftedFunction F a h.choose else 0

theorem sliceFunction_of_mem_upperBoundary (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ fiberMaxLocus S F a) : sliceFunction S F a (projRat x) = heightShiftedFunction F a x := by
  unfold sliceFunction
  have h : ∃ x' ∈ fiberMaxLocus S F a, projRat x' = projRat x := ⟨x, hx, rfl⟩
  rw [dif_pos h]
  obtain ⟨hmem, hproj⟩ := h.choose_spec
  rw [upperBoundary_unique hc hF hw hmem hx hproj]

theorem le_sliceFunction (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a) {y : Fin (m + 1) → ℚ}
    (hy : y ∈ S.support) : heightShiftedFunction F a y ≤ sliceFunction S F a (projRat y) := by
  obtain ⟨x, hx, hxy⟩ := exists_mem_upperBoundary_of_mem_support hc hF hw hy
  rw [← hxy, sliceFunction_of_mem_upperBoundary hc hF hw hx]
  exact (mem_upperBoundary.1 hx).2 y hy hxy.symm

theorem exists_mem_upperBoundary_of_mem_cone (hΔ : Δ.IsRefinement Δ₀) (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a)
    {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones) {z : Fin m → ℚ} (hz : z ∈ rationalCone σ₀) :
    ∃ x ∈ fiberMaxLocus S F a, projRat x = z := by
  have hz₀ : z ∈ Δ₀.support := mem_regularFan_support.2 ⟨σ₀, hσ₀, hz⟩
  rw [← hΔ.1] at hz₀
  obtain ⟨x₀, hx₀, rfl⟩ := exists_projection_eq hc hz₀
  exact exists_mem_upperBoundary_of_mem_support hc hF hw hx₀

theorem sliceFunction_concave (hΔ : Δ.IsRefinement Δ₀) (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a)
    {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones) {z₁ z₂ : Fin m → ℚ} (h₁ : z₁ ∈ rationalCone σ₀)
    (h₂ : z₂ ∈ rationalCone σ₀) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t * sliceFunction S F a z₁ + (1 - t) * sliceFunction S F a z₂ ≤ sliceFunction S F a (t • z₁ + (1 - t) • z₂) := by
  obtain ⟨x₁, hx₁, rfl⟩ := exists_mem_upperBoundary_of_mem_cone hΔ hc hF hw hσ₀ h₁
  obtain ⟨x₂, hx₂, rfl⟩ := exists_mem_upperBoundary_of_mem_cone hΔ hc hF hw hσ₀ h₂
  rw [sliceFunction_of_mem_upperBoundary hc hF hw hx₁, sliceFunction_of_mem_upperBoundary hc hF hw hx₂]
  obtain ⟨hmem, -, hle⟩ := heightShiftedFunction_concave a hc hF hσ₀ hx₁.1 h₁ hx₂.1 h₂ h0 h1
  have hp : projRat (t • x₁ + (1 - t) • x₂) = t • projRat x₁ + (1 - t) • projRat x₂ := by
    rw [projection_add, projection_smul, projection_smul]
  rw [← hp]
  exact hle.trans (le_sliceFunction hc hF hw hmem)

end Desingularization.WeakFactorization.Fans.CobordismSlice
