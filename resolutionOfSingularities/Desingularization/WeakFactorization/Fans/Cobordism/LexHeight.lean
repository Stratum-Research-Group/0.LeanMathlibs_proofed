import Desingularization.WeakFactorization.Fans.Cobordism.UpperHeight
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem lexHeight_lowerVertex (Δ₀ : RegularFan m) (D : ℚ) (v : Fin m → ℤ) :
    lexHeight Δ₀ D (lowerVertex v) = D ^ ((rays Δ₀).filter (fun u => toLex v < toLex u)).card := by
  unfold lexHeight lowerVertex
  rw [liftWithHeight_last, if_pos rfl, projInt_liftWithHeight]

theorem lexHeight_upperVertex {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} (h : CobordismHypotheses Δ₀ Δ' ψ) {w : Fin m → ℤ}
    (hw : w ∈ rays Δ') (D : ℚ) : lexHeight Δ₀ D (upperVertex Δ₀ Δ' ψ w) = 0 := by
  have hpos : 0 < upperVertexHeight Δ₀ Δ' ψ w := (upperHeightIntegralOnRays Δ₀ Δ' ψ h w hw).2
  unfold lexHeight upperVertex
  rw [liftWithHeight_last, if_neg hpos.ne']

theorem lexHeight_lowerVertex_pos (Δ₀ : RegularFan m) {D : ℚ} (hD : 1 ≤ D) (v : Fin m → ℤ) :
    0 < lexHeight Δ₀ D (lowerVertex v) := by
  rw [lexHeight_lowerVertex]
  exact pow_pos (lt_of_lt_of_le one_pos hD) _

theorem mul_lexHeight_lowerVertex_le (Δ₀ : RegularFan m) {D : ℚ} (hD : 1 ≤ D) {u v : Fin m → ℤ} (hv : v ∈ rays Δ₀)
    (huv : toLex u < toLex v) : D * lexHeight Δ₀ D (lowerVertex v) ≤ lexHeight Δ₀ D (lowerVertex u) := by
  rw [lexHeight_lowerVertex, lexHeight_lowerVertex, ← pow_succ']
  apply pow_le_pow_right₀ hD
  have hsub : insert v ((rays Δ₀).filter (fun u' => toLex v < toLex u')) ⊆
      (rays Δ₀).filter (fun u' => toLex u < toLex u') := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | hx
    · exact ⟨hv, huv⟩
    · rw [Finset.mem_filter] at hx
      exact ⟨hx.1, lt_trans huv hx.2⟩
  have hnot : v ∉ (rays Δ₀).filter (fun u' => toLex v < toLex u') := by
    rw [Finset.mem_filter]
    exact fun hx => lt_irrefl _ hx.2
  calc ((rays Δ₀).filter (fun u' => toLex v < toLex u')).card + 1
      = (insert v ((rays Δ₀).filter (fun u' => toLex v < toLex u'))).card :=
        (Finset.card_insert_of_notMem hnot).symm
    _ ≤ _ := Finset.card_le_card hsub

end Desingularization.WeakFactorization.Fans.Cobordism
