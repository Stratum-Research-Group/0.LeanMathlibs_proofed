import Mathlib
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesArcRestriction

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries Statement.RationalCharts CodimOne.PowerSeries CodimOne.ClosedForms TerminalCase

variable {K : Type u} [Field K] {n : ℕ}

noncomputable def linearCoordChangeFamily (M : Matrix (Fin n) (Fin n) (PowerSeries K)) : Option (Fin n) → MvPowerSeries (Option (Fin n)) K :=
  fun v => v.elim (X none) (fun i => ∑ l, includeTVariable K n (M i l) * X (some l))

theorem hasSubst_linearCoordChangeFamily (M : Matrix (Fin n) (Fin n) (PowerSeries K)) : HasSubst (linearCoordChangeFamily M) :=
  hasSubst_of_constantCoeff_zero fun v => by
    cases v with
    | none => simp [linearCoordChangeFamily]
    | some i => simp [linearCoordChangeFamily, map_sum]

noncomputable def linearCoordChange (M : Matrix (Fin n) (Fin n) (PowerSeries K)) :
    MvPowerSeries (Option (Fin n)) K →ₐ[K] MvPowerSeries (Option (Fin n)) K := substAlgHom (hasSubst_linearCoordChangeFamily M)

theorem linearCoordChange_X (M : Matrix (Fin n) (Fin n) (PowerSeries K)) (v : Option (Fin n)) : linearCoordChange M (X v) = linearCoordChangeFamily M v := by
  rw [linearCoordChange, substAlgHom_X]

theorem linearCoordChange_apply (M : Matrix (Fin n) (Fin n) (PowerSeries K)) (g : MvPowerSeries (Option (Fin n)) K) :
    linearCoordChange M g = subst (linearCoordChangeFamily M) g := by rw [linearCoordChange, coe_substAlgHom]

theorem linearCoordChange_includeTVariable (M : Matrix (Fin n) (Fin n) (PowerSeries K)) (f : PowerSeries K) : linearCoordChange M (includeTVariable K n f) = includeTVariable K n f := by
  rw [linearCoordChange_apply, includeTVariable, coe_substAlgHom, subst_comp_subst_apply hasSubst_includeTVariableFamily (hasSubst_linearCoordChangeFamily M)]
  congr 1
  funext u
  rw [← linearCoordChange_apply, linearCoordChange_X]; rfl

set_option maxHeartbeats 850000 in
theorem linearCoordChange_comp (M M' : Matrix (Fin n) (Fin n) (PowerSeries K)) (g : MvPowerSeries (Option (Fin n)) K) :
    linearCoordChange M (linearCoordChange M' g) = linearCoordChange (M' * M) g := by
  rw [linearCoordChange_apply M' g, linearCoordChange_apply, linearCoordChange_apply, subst_comp_subst_apply (hasSubst_linearCoordChangeFamily M') (hasSubst_linearCoordChangeFamily M)]
  congr 1
  funext v
  rw [← linearCoordChange_apply]
  cases v with
  | none => rw [show linearCoordChangeFamily M' none = X none from rfl, linearCoordChange_X]; rfl
  | some i =>
    rw [show linearCoordChangeFamily M' (some i) = ∑ l, includeTVariable K n (M' i l) * X (some l) from rfl, map_sum]
    simp_rw [map_mul, linearCoordChange_includeTVariable, linearCoordChange_X]
    show ∑ l, includeTVariable K n (M' i l) * ∑ r, includeTVariable K n (M l r) * X (some r) = ∑ r, includeTVariable K n ((M' * M) i r) * X (some r)
    simp_rw [Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul, ← _root_.mul_assoc, ← map_mul]
    exact Finset.sum_comm

theorem linearCoordChange_one (g : MvPowerSeries (Option (Fin n)) K) : linearCoordChange (1 : Matrix (Fin n) (Fin n) (PowerSeries K)) g = g := by
  classical
  rw [linearCoordChange_apply]
  have : linearCoordChangeFamily (1 : Matrix (Fin n) (Fin n) (PowerSeries K)) = MvPowerSeries.X := by
    funext v
    cases v with
    | none => rfl
    | some i =>
      show ∑ l, includeTVariable K n ((1 : Matrix (Fin n) (Fin n) (PowerSeries K)) i l) * X (some l) = X (some i)
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [Matrix.one_apply_ne (Ne.symm hl)]
      · simp
  rw [this, subst_self]; rfl

theorem restrictXZero_linearCoordChange (M : Matrix (Fin n) (Fin n) (PowerSeries K)) (g : MvPowerSeries (Option (Fin n)) K) :
    restrictXZero K n (linearCoordChange M g) = restrictXZero K n g := by
  rw [restrictXZero, coe_substAlgHom, linearCoordChange_apply, subst_comp_subst_apply (hasSubst_linearCoordChangeFamily M) hasSubst_restrictXZeroFamily]
  congr 1
  funext v
  rw [← coe_substAlgHom hasSubst_restrictXZeroFamily, ← restrictXZero]
  cases v with
  | none => rw [show linearCoordChangeFamily M none = X none from rfl, restrictXZero_X_none]; rfl
  | some i =>
    rw [show linearCoordChangeFamily M (some i) = ∑ l, includeTVariable K n (M i l) * X (some l) from rfl, map_sum]
    simp [restrictXZero_X_some, restrictXZeroFamily]

theorem linearCoordChange_mem_curveIdeal (M : Matrix (Fin n) (Fin n) (PowerSeries K)) {g : MvPowerSeries (Option (Fin n)) K}
    (h : g ∈ curveIdeal K n) : linearCoordChange M g ∈ curveIdeal K n := by
  have : curveIdeal K n ≤ (curveIdeal K n).comap (linearCoordChange M).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    show linearCoordChange M (X (some i)) ∈ curveIdeal K n
    rw [linearCoordChange_X]
    show ∑ l, includeTVariable K n (M i l) * X (some l) ∈ curveIdeal K n
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩ : (X (some l) : MvPowerSeries (Option (Fin n)) K) ∈ curveIdeal K n)
  exact this h

theorem linearCoordChange_mem_curveIdeal_sq (M : Matrix (Fin n) (Fin n) (PowerSeries K)) {g : MvPowerSeries (Option (Fin n)) K}
    (h : g ∈ curveIdeal K n ^ 2) : linearCoordChange M g ∈ curveIdeal K n ^ 2 := by
  rw [pow_two] at h ⊢
  refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun x y hx hy => ?_
  · rw [map_mul]; exact Ideal.mul_mem_mul (linearCoordChange_mem_curveIdeal M hx) (linearCoordChange_mem_curveIdeal M hy)
  · rw [map_add]; exact add_mem hx hy

theorem constantCoeff_linearCoordChange_eq_zero (M : Matrix (Fin n) (Fin n) (PowerSeries K)) (g : MvPowerSeries (Option (Fin n)) K)
    (h : constantCoeff g = 0) : constantCoeff (linearCoordChange M g) = 0 := by
  rw [linearCoordChange_apply]
  exact MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_linearCoordChangeFamily M) (fun v => by cases v <;> simp [linearCoordChangeFamily, map_sum]) h

end Foliation.AllRanks.Local.GoodLocus
