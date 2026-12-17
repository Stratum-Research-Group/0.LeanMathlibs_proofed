import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointEvaluation
open Set Filter Topology

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

variable (E) in
def unitBallSubring : Subring E where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_unitBallSubring_iff {x : E} : x ∈ unitBallSubring E ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem norm_sub_le_max (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_eq_of_norm_sub_lt {a b : E} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ ‖b‖ := by
    have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    have := IsUltrametricDist.norm_add_le_max (b - a) a
    rwa [sub_add_cancel] at this
  rw [norm_sub_rev] at h
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h3 (not_le.2 h)
  · exact le_antisymm h1 h3

theorem coe_eval_unitBallSubring (P : Polynomial (unitBallSubring E)) (z : unitBallSubring E) :
    ((P.eval z : unitBallSubring E) : E) = (P.map (unitBallSubring E).subtype).eval (z : E) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (unitBallSubring E).subtype z).symm

theorem coeffs_subset_unitBallSubring {P : Polynomial E} (hP : ∀ i, ‖P.coeff i‖ ≤ 1) :
    (↑P.coeffs : Set E) ⊆ unitBallSubring E := by
  intro z hz
  obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hz
  exact hP n

theorem eval_add_eq_taylor_second_order {P : Polynomial E} (hP : ∀ i, ‖P.coeff i‖ ≤ 1) {x h : E} (hx : ‖x‖ ≤ 1)
    (hh : ‖h‖ ≤ 1) : ‖P.eval x‖ ≤ 1 ∧ ‖P.derivative.eval x‖ ≤ 1 ∧
      ∃ c : E, ‖c‖ ≤ 1 ∧ P.eval (x + h) = P.eval x + P.derivative.eval x * h + c * h ^ 2 := by
  set Q := P.toSubring (unitBallSubring E) (coeffs_subset_unitBallSubring hP)
  have hQ : Q.map (unitBallSubring E).subtype = P := Polynomial.map_toSubring _ _ _
  have hQ' : Q.derivative.map (unitBallSubring E).subtype = P.derivative := by
    rw [← Polynomial.derivative_map, hQ]
  obtain ⟨c, hc⟩ := Polynomial.binomExpansion Q ⟨x, hx⟩ ⟨h, hh⟩
  have e := congrArg (fun z : unitBallSubring E => (z : E)) hc
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow] at e
  rw [coe_eval_unitBallSubring, coe_eval_unitBallSubring, coe_eval_unitBallSubring, hQ, hQ'] at e
  refine ⟨?_, ?_, c, c.2, e⟩
  · have := (Q.eval ⟨x, hx⟩).2
    rwa [mem_unitBallSubring_iff, coe_eval_unitBallSubring, hQ] at this
  · have := (Q.derivative.eval ⟨x, hx⟩).2
    rwa [mem_unitBallSubring_iff, coe_eval_unitBallSubring, hQ'] at this

theorem norm_derivative_coeff_le_one {P : Polynomial E} (hP : ∀ i, ‖P.coeff i‖ ≤ 1) (i : ℕ) :
    ‖P.derivative.coeff i‖ ≤ 1 := by
  rw [Polynomial.coeff_derivative, norm_mul]
  have : ‖((i : E) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one E (i + 1)
    simpa using this
  exact mul_le_one₀ (hP _) (norm_nonneg _) this

theorem norm_eval_sub_eval_le {P : Polynomial E} (hP : ∀ i, ‖P.coeff i‖ ≤ 1) {x y : E} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : ‖P.eval y - P.eval x‖ ≤ ‖y - x‖ := by
  have hh : ‖y - x‖ ≤ 1 := (norm_sub_le_max y x).trans (max_le hy hx)
  obtain ⟨-, h1, c, hc, e⟩ := eval_add_eq_taylor_second_order hP hx hh
  rw [add_sub_cancel] at e
  rw [e]
  have : P.eval x + P.derivative.eval x * (y - x) + c * (y - x) ^ 2 - P.eval x =
      (y - x) * (P.derivative.eval x + c * (y - x)) := by ring
  rw [this, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  rw [norm_mul]
  exact mul_le_one₀ hc (norm_nonneg _) hh

theorem eval_mem_of_coeff_mem (C : Subring E) {P : Polynomial E} (hP : ∀ i, P.coeff i ∈ C) {x : E}
    (hx : x ∈ C) : P.eval x ∈ C := by
  rw [Polynomial.eval_eq_sum_range]
  exact C.sum_mem fun i _ => C.mul_mem (hP i) (C.pow_mem hx i)

theorem derivative_coeff_mem (C : Subring E) {P : Polynomial E} (hP : ∀ i, P.coeff i ∈ C) (i : ℕ) :
    P.derivative.coeff i ∈ C := by
  rw [Polynomial.coeff_derivative]
  exact C.mul_mem (hP _) (C.add_mem (natCast_mem C i) C.one_mem)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
