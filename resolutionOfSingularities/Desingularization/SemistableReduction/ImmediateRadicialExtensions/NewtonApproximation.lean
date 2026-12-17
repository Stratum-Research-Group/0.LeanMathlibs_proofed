import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SmallIntegralMonicValues
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace PowerSpanApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {E : Subfield M} {θ : M}

theorem exists_monic_norm_eval_le_newton (hθ : ‖θ‖ ≤ 1) {r : ℕ} (hr : 0 < r)
    (hon : ∀ f : M[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) → ∀ i, ‖f.coeff i‖ ≤ ‖f.eval θ‖)
    {g W : M[X]} (hgI : HasSmallCoeffsIn E 1 g) (hgθ : g.eval θ = 0) (hW : HasSmallCoeffsIn E 1 W)
    {g₁ : M[X]} (hg₁m : g₁.Monic) (hg₁d : g₁.natDegree = r) (hg₁ : HasSmallCoeffsIn E 1 g₁)
    (hδ1 : ‖g₁.eval θ‖ ≤ 1) :
    ∃ g₂ : M[X], g₂.Monic ∧ g₂.natDegree = r ∧ HasSmallCoeffsIn E 1 g₂ ∧
      ‖g₂.eval θ‖ ≤ max ‖(derivative g).eval θ * W.eval θ - 1‖ ‖g₁.eval θ‖ * ‖g₁.eval θ‖ := by
  set c := g₁.eval θ with hc
  set δ := ‖c‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hg₁1 : g₁ ≠ 1 := fun h => by rw [h, natDegree_one] at hg₁d; omega
  obtain ⟨hq, hρ⟩ := hasSmallCoeffsIn_one_divByMonic_and_modByMonic hg₁m hg₁ hgI
  set q := g /ₘ g₁ with hqd
  set ρ := g %ₘ g₁ with hρd
  have hdec : ρ + g₁ * q = g := modByMonic_add_div g g₁
  have e1 : ρ.eval θ = -(c * q.eval θ) := by
    have := congrArg (eval θ) hdec
    rw [eval_add, eval_mul, hgθ] at this
    rw [hc]; linear_combination this
  have hqθ : ‖q.eval θ‖ ≤ 1 := hq.norm_eval_le zero_le_one hθ
  have hρdeg : ρ.natDegree < r := hg₁d ▸ natDegree_modByMonic_lt _ hg₁m hg₁1
  have hρδ : HasSmallCoeffsIn E δ ρ := fun i => ⟨(hρ i).1, by
    refine (hon ρ hρdeg (fun j => (hρ j).1) i).trans ?_
    rw [e1, norm_neg, norm_mul]
    exact mul_le_of_le_one_right hδ0 hqθ⟩
  set P := ρ * derivative g₁ * W with hPd
  have hP : HasSmallCoeffsIn E δ P := by
    have := (hρδ.mul hδ0 zero_le_one hg₁.derivative).mul (mul_nonneg hδ0 zero_le_one)
      zero_le_one hW
    simpa using this
  obtain ⟨hq₂, hρ₂⟩ := hasSmallCoeffsIn_divByMonic_and_modByMonic hg₁m hg₁ hP
  set q₂ := P /ₘ g₁ with hq₂d
  set ρ₂ := P %ₘ g₁ with hρ₂d
  have hdec₂ : ρ₂ + g₁ * q₂ = P := modByMonic_add_div P g₁
  have hdeg₂ : ρ₂.degree < g₁.degree := degree_modByMonic_lt _ hg₁m
  refine ⟨g₁ + ρ₂, hg₁m.add_of_left hdeg₂, ?_, hg₁.add (hρ₂.mono hδ1), ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt hdeg₂, hg₁d]
  have e2 : P.eval θ = ρ.eval θ * (derivative g₁).eval θ * W.eval θ := by
    rw [hPd, eval_mul, eval_mul]
  have e3 : P.eval θ = ρ₂.eval θ + c * q₂.eval θ := by
    rw [← hdec₂, eval_add, eval_mul]
  have e4 : (derivative g).eval θ = (derivative ρ).eval θ + (derivative g₁).eval θ * q.eval θ +
      c * (derivative q).eval θ := by
    rw [← hdec, derivative_add, derivative_mul, eval_add, eval_add, eval_mul, eval_mul]; ring
  set Y := (derivative g).eval θ
  set Wt := W.eval θ
  have hid : (g₁ + ρ₂).eval θ = c * (-(Y * Wt - 1) + ((derivative ρ).eval θ +
      c * (derivative q).eval θ) * Wt - q₂.eval θ) := by
    rw [eval_add]
    linear_combination (-1 : M) * e3 + e2 + c * Wt * e4 + (derivative g₁).eval θ * Wt * e1
  rw [hid, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hδ0
  have hWt : ‖Wt‖ ≤ 1 := hW.norm_eval_le zero_le_one hθ
  have hA : ‖((derivative ρ).eval θ + c * (derivative q).eval θ) * Wt‖ ≤ δ := by
    rw [norm_mul]
    refine mul_le_of_le_one_right hδ0 hWt |>.trans' ?_
    refine mul_le_mul_of_nonneg_right ((norm_add_le_max _ _).trans (max_le ?_ ?_)) (norm_nonneg _)
    · exact hρδ.derivative.norm_eval_le hδ0 hθ
    · rw [norm_mul]; exact mul_le_of_le_one_right hδ0 (hq.derivative.norm_eval_le zero_le_one hθ)
  have hB : ‖q₂.eval θ‖ ≤ δ := hq₂.norm_eval_le hδ0 hθ
  refine (norm_sub_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · rw [norm_neg]; exact le_max_left _ _
  · exact hA.trans (le_max_right _ _)
  · exact hB.trans (le_max_right _ _)

end PowerSpanApproximation
end Desingularization.SemistableReduction.AlgClosedValuedFields
