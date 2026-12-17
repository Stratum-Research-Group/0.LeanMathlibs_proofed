import Desingularization.WeakFactorization.Fans.Cobordism.CoordinateSums
import Desingularization.WeakFactorization.Fans.Cobordism.Faces
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem isPrimitive_liftWithHeight {v : Fin m → ℤ} (hv : IsPrimitive v) (h : ℤ) : IsPrimitive (liftWithHeight v h) := by
  unfold IsPrimitive at hv ⊢
  have hd : Finset.univ.gcd (liftWithHeight v h) ∣ 1 := by
    rw [← hv]
    apply Finset.dvd_gcd
    intro i _
    have hi : liftWithHeight v h (Fin.castSucc i) = v i := by simp [liftWithHeight]
    rw [← hi]
    exact Finset.gcd_dvd (Finset.mem_univ _)
  have hnonneg : 0 ≤ Finset.univ.gcd (liftWithHeight v h) :=
    Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  exact Int.eq_one_of_dvd_one hnonneg hd

theorem cobordismConesPrimitive : CobordismConesPrimitive := by
  intro m Δ₀ Δ' ψ _ σ hσ v hv
  unfold cobordismCones at hσ
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hσ
  obtain ⟨hx', -⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, hx2⟩ := Finset.mem_product.mp hx'
  obtain ⟨hS, hτ⟩ := Finset.mem_product.mp hx2
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hwr : w ∈ rays Δ₀ := Finset.mem_powerset.mp hS hw
    unfold rays at hwr
    obtain ⟨ρ, hρ, hwρ⟩ := Finset.mem_biUnion.mp hwr
    exact isPrimitive_liftWithHeight (isPrimitive_of_mem_cones hρ hwρ) 0
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact isPrimitive_liftWithHeight (isPrimitive_of_mem_cones hτ hw) _

end Desingularization.WeakFactorization.Fans.Cobordism
