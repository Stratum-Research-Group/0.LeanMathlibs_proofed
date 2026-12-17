import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.CommutativeAlgebra.Saturation
import Desingularization.SemistableReduction.SeriesFamilies.ChiMultiples
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.FreeFactorSplitting
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (C : ToricChart k K)

theorem monomial_zero : C.monomial 0 = 1 := by
  unfold ToricChart.monomial
  rw [ofAdd_zero, map_one, Units.val_one]

theorem monomial_add (x y : Fin C.dim → ℤ) : C.monomial (x + y) = C.monomial x * C.monomial y := by
  unfold ToricChart.monomial
  rw [ofAdd_add, map_mul, Units.val_mul]

theorem monomial_ne_zero (x : Fin C.dim → ℤ) : C.monomial x ≠ 0 := by
  unfold ToricChart.monomial
  exact Units.ne_zero _

theorem monomial_neg (x : Fin C.dim → ℤ) : C.monomial (-x) = (C.monomial x)⁻¹ := by
  unfold ToricChart.monomial
  rw [ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

theorem monomial_sub (x y : Fin C.dim → ℤ) : C.monomial (x - y) = C.monomial x / C.monomial y := by
  rw [sub_eq_add_neg, monomial_add, monomial_neg, div_eq_mul_inv]

theorem monomial_nsmul (x : Fin C.dim → ℤ) (m : ℕ) : C.monomial (m • x) = C.monomial x ^ m := by
  unfold ToricChart.monomial
  rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem monomial_mem_of_mem_closure {R : Subalgebra k K} {T : Set (Fin C.dim → ℤ)} (hT : ∀ t ∈ T, C.monomial t ∈ R)
    {x : Fin C.dim → ℤ} (hx : x ∈ AddSubmonoid.closure T) : C.monomial x ∈ R := by
  induction hx using AddSubmonoid.closure_induction with
  | mem t ht => exact hT t ht
  | zero => rw [monomial_zero]; exact R.one_mem
  | add a b _ _ ha hb => rw [monomial_add]; exact R.mul_mem ha hb

end

section
variable {n : ℕ}

theorem eq_zero_on_saturation_of_eq_zero (φ : (Fin n → ℤ) →+ ℤ) {T : Set (Fin n → ℤ)} (hT : ∀ t ∈ T, φ t = 0) :
    ∀ a ∈ _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (AddSubmonoid.closure T), φ a = 0 := by
  have hcl : ∀ y ∈ AddSubmonoid.closure T, φ y = 0 := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem t ht => exact hT t ht
    | zero => exact map_zero φ
    | add y₁ y₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  intro a ha
  obtain ⟨m, hm, hma⟩ := ha
  have h := hcl _ hma
  rw [map_nsmul, nsmul_eq_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · omega
  · exact h

theorem exists_nsmul_sub_mem_of_nsmul {Q : AddSubmonoid (Fin n → ℤ)} (hsat : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q → a ∈ Q)
    {a₀ : Fin n → ℤ} (ha₀ : a₀ ∈ Q) {x : Fin n → ℤ} {m : ℕ} (hm : 0 < m)
    (h : ∃ N : ℕ, N • a₀ - m • x ∈ Q) :
    ∃ N : ℕ, N • a₀ - x ∈ Q := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, hsat _ m hm ?_⟩
  have hk : ((m - 1) * N) • a₀ ∈ Q := Q.nsmul_mem ha₀ _
  have heq : m • (N • a₀ - x) = (N • a₀ - m • x) + ((m - 1) * N) • a₀ := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, smul_sub, mul_smul, add_smul, add_smul, one_smul, one_smul]
    abel
  rw [heq]
  exact Q.add_mem hN hk

theorem exists_nsmul_sub_mem_of_mem_closure {Q : AddSubmonoid (Fin n → ℤ)} {a₀ : Fin n → ℤ} {T : Set (Fin n → ℤ)}
    (hT : ∀ t ∈ T, ∃ N : ℕ, N • a₀ - t ∈ Q) :
    ∀ y ∈ AddSubmonoid.closure T, ∃ N : ℕ, N • a₀ - y ∈ Q := by
  intro y hy
  induction hy using AddSubmonoid.closure_induction with
  | mem t ht => exact hT t ht
  | zero => exact ⟨0, by rw [zero_smul, sub_zero]; exact Q.zero_mem⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, hN₁⟩ := h₁
    obtain ⟨N₂, hN₂⟩ := h₂
    refine ⟨N₁ + N₂, ?_⟩
    have heq : (N₁ + N₂) • a₀ - (y₁ + y₂) = (N₁ • a₀ - y₁) + (N₂ • a₀ - y₂) := by
      rw [add_smul]; abel
    rw [heq]
    exact Q.add_mem hN₁ hN₂

theorem exists_nsmul_sub_mem_of_mem_saturation {Q : AddSubmonoid (Fin n → ℤ)} (hsat : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q → a ∈ Q)
    {a₀ : Fin n → ℤ} (ha₀ : a₀ ∈ Q) {T : Set (Fin n → ℤ)} (hT : ∀ t ∈ T, ∃ N : ℕ, N • a₀ - t ∈ Q) :
    ∀ x ∈ _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (AddSubmonoid.closure T), ∃ N : ℕ, N • a₀ - x ∈ Q := by
  intro x hx
  obtain ⟨m, hm, hmx⟩ := hx
  exact exists_nsmul_sub_mem_of_nsmul hsat ha₀ hm (exists_nsmul_sub_mem_of_mem_closure hT _ hmx)

end
end Desingularization.WeakFactorization.FreeFactorSplitting
