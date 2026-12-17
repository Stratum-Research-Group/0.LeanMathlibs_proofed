import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.WeierstrassDegree
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K : Subfield P)

lemma isOrthogonal_cons {d : ℕ} (y : Fin d → P) (ξ : P) (cs : Fin d → P) (hcs : ∀ b, cs b ∈ K)
    (hmin : ∀ c' : Fin d → P, (∀ b, c' b ∈ K) → ‖ξ - ∑ b, cs b * y b‖ ≤ ‖ξ - ∑ b, c' b * y b‖)
    (a : P) (ha : a ∈ K) (c : Fin d → P) (hc : ∀ b, c b ∈ K) :
    ‖a‖ * ‖ξ - ∑ b, cs b * y b‖ ≤ ‖a * (ξ - ∑ b, cs b * y b) + ∑ b, c b * y b‖ ∧
      ‖∑ b, c b * y b‖ ≤ ‖a * (ξ - ∑ b, cs b * y b) + ∑ b, c b * y b‖ := by
  set w := ξ - ∑ b, cs b * y b
  have h1 : ‖a‖ * ‖w‖ ≤ ‖a * w + ∑ b, c b * y b‖ := by
    by_cases ha0 : a = 0
    · simp [ha0]
    have : a * w + ∑ b, c b * y b = a * (ξ - ∑ b, (cs b - a⁻¹ * c b) * y b) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      have : ∀ b, a * (a⁻¹ * c b * y b) = c b * y b := fun b => by field_simp
      simp only [this]; ring
    rw [this, norm_mul]
    exact mul_le_mul_of_nonneg_left (hmin _ fun b => sub_mem (hcs b) (mul_mem (inv_mem ha) (hc b)))
      (norm_nonneg _)
  refine ⟨h1, ?_⟩
  have e : ∑ b, c b * y b = (a * w + ∑ b, c b * y b) + -(a * w) := by ring
  calc ‖∑ b, c b * y b‖ = ‖(a * w + ∑ b, c b * y b) + -(a * w)‖ := congrArg _ e
    _ ≤ max ‖a * w + ∑ b, c b * y b‖ ‖-(a * w)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ _ := max_le le_rfl (by rw [norm_neg, norm_mul]; exact h1)

lemma norm_fin_one_apply (F : Fin 1 → P) : ‖F‖ = ‖F 0‖ := by
  have : F = fun _ => F 0 := funext fun t => by rw [Subsingleton.elim t 0]
  rw [this]; exact pi_norm_const _

def IsOrthogonalFamily {d : ℕ} (y : Fin d → P) : Prop :=
  (∀ b, ‖y b‖ = 1) ∧ ∀ c : Fin d → P, (∀ b, c b ∈ K) → ∀ b, ‖c b‖ ≤ ‖∑ b', c b' * y b'‖

theorem exists_orthogonal (hBA : BestApproximation.{u}) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K, ‖x‖ = r) : ∀ (r : ℕ) (x : Fin r → P),
    ∃ (d : ℕ) (y : Fin d → P) (β : Fin r → Fin d → P) (γ : Fin d → Fin r → P),
      (∀ s b, β s b ∈ K) ∧ (∀ b s, γ b s ∈ K) ∧ IsOrthogonalFamily K y ∧ (∀ b, y b = ∑ s, γ b s * x s) ∧
      ∀ s, x s = ∑ b, β s b * y b := by
  intro r
  induction r with
  | zero =>
    intro x
    exact ⟨0, fun b => b.elim0, fun s => s.elim0, fun b => b.elim0, fun s => s.elim0, fun b => b.elim0,
      ⟨fun b => b.elim0, fun _ _ b => b.elim0⟩, fun b => b.elim0, fun s => s.elim0⟩
  | succ r ih =>
    intro x
    obtain ⟨d, y, β, γ, hβ, hγ, ⟨hy1, hyo⟩, hyx, hxy⟩ := ih (fun s => x (Fin.castSucc s))
    set ξ := x (Fin.last r) with hξ
    obtain ⟨cs, hcs⟩ := hBA P K hsph 1 d (fun b _ => y b) (fun _ => ξ)
    have hmin : ∀ c' : Fin d → P, (∀ b, c' b ∈ K) →
        ‖ξ - ∑ b, (cs b : P) * y b‖ ≤ ‖ξ - ∑ b, c' b * y b‖ := by
      intro c' hc'
      have := hcs (fun b => ⟨c' b, hc' b⟩)
      rw [norm_fin_one_apply, norm_fin_one_apply] at this
      simpa [Finset.sum_apply, smul_eq_mul] using this
    set w := ξ - ∑ b, (cs b : P) * y b with hw_def
    by_cases hw : w = 0
    · refine ⟨d, y, Fin.lastCases (fun b => (cs b : P)) β, fun b => Fin.lastCases 0 (γ b), ?_, ?_,
        ⟨hy1, hyo⟩, ?_, ?_⟩
      · intro s b
        induction s using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact (cs b).2
        | cast s => simp only [Fin.lastCases_castSucc]; exact hβ s b
      · intro b s
        induction s using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact zero_mem _
        | cast s => simp only [Fin.lastCases_castSucc]; exact hγ b s
      · intro b
        rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul,
          add_zero]
        exact hyx b
      · intro s
        induction s using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; rw [← hξ]; exact (sub_eq_zero.1 hw)
        | cast s => simp only [Fin.lastCases_castSucc]; exact hxy s
    · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
      obtain ⟨π, hπK, hπ⟩ := honto ‖w‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
      have hπ0 : π ≠ 0 := by
        intro h; rw [h, norm_zero] at hπ; exact (inv_pos.2 hwn).ne' hπ.symm
      have hπw : ‖π * w‖ = 1 := by rw [norm_mul, hπ, inv_mul_cancel₀ hwn.ne']
      let y' : Fin (d + 1) → P := Fin.lastCases (π * w) y
      let β' : Fin (r + 1) → Fin (d + 1) → P :=
        Fin.lastCases (Fin.lastCases π⁻¹ fun b => (cs b : P)) (fun s => Fin.lastCases 0 (β s))
      let γ' : Fin (d + 1) → Fin (r + 1) → P :=
        Fin.lastCases (Fin.lastCases π fun s => -(π * ∑ b, (cs b : P) * γ b s))
          (fun b => Fin.lastCases 0 (γ b))
      refine ⟨d + 1, y', β', γ', ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro s b
        induction s using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => simp only [β', Fin.lastCases_last]; exact inv_mem hπK
          | cast b => simp only [β', Fin.lastCases_last, Fin.lastCases_castSucc]; exact (cs b).2
        | cast s =>
          induction b using Fin.lastCases with
          | last => simp only [β', Fin.lastCases_last, Fin.lastCases_castSucc]; exact zero_mem _
          | cast b => simp only [β', Fin.lastCases_castSucc]; exact hβ s b
      · intro b s
        induction b using Fin.lastCases with
        | last =>
          induction s using Fin.lastCases with
          | last => simp only [γ', Fin.lastCases_last]; exact hπK
          | cast s =>
            simp only [γ', Fin.lastCases_last, Fin.lastCases_castSucc]
            exact neg_mem (mul_mem hπK (sum_mem fun b _ => mul_mem (cs b).2 (hγ b s)))
        | cast b =>
          induction s using Fin.lastCases with
          | last => simp only [γ', Fin.lastCases_last, Fin.lastCases_castSucc]; exact zero_mem _
          | cast s => simp only [γ', Fin.lastCases_castSucc]; exact hγ b s
      · intro b
        induction b using Fin.lastCases with
        | last => simp only [y', Fin.lastCases_last]; exact hπw
        | cast b => simp only [y', Fin.lastCases_castSucc]; exact hy1 b
      · intro c hc b'
        have hsum : ∑ b, c b * y' b = (c (Fin.last d) * π) * w + ∑ b, c (Fin.castSucc b) * y b := by
          rw [Fin.sum_univ_castSucc]; simp only [y', Fin.lastCases_last, Fin.lastCases_castSucc]; ring
        have hst := isOrthogonal_cons K y ξ (fun b => (cs b : P)) (fun b => (cs b).2) hmin (c (Fin.last d) * π)
          (mul_mem (hc _) hπK) (fun b => c (Fin.castSucc b)) (fun b => hc _)
        rw [hsum]
        induction b' using Fin.lastCases with
        | last =>
          refine le_trans (le_of_eq ?_) hst.1
          rw [norm_mul, mul_assoc, ← norm_mul, hπw, mul_one]
        | cast b => exact (hyo _ (fun b => hc _) b).trans hst.2
      · intro b
        induction b using Fin.lastCases with
        | last =>
          simp only [y', γ', Fin.lastCases_last, Fin.sum_univ_castSucc, Fin.lastCases_castSucc]
          rw [hw_def]
          simp only [hyx, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
          ring_nf
          simp only [Finset.mul_sum, mul_assoc]
          rfl
        | cast b =>
          simp only [y', γ', Fin.lastCases_castSucc, Fin.sum_univ_castSucc, Fin.lastCases_last, zero_mul,
            add_zero]
          exact hyx b
      · intro s
        induction s using Fin.lastCases with
        | last =>
          simp only [β', y', Fin.lastCases_last, Fin.sum_univ_castSucc, Fin.lastCases_castSucc]
          rw [← mul_assoc, inv_mul_cancel₀ hπ0, one_mul, hw_def]; ring
        | cast s =>
          simp only [β', y', Fin.lastCases_castSucc, Fin.sum_univ_castSucc, Fin.lastCases_last, zero_mul,
            add_zero]
          exact hxy s

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator
