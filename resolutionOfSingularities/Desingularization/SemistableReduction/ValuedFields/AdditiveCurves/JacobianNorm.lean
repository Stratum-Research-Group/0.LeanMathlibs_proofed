import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MultivariateTaylor
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

open MvPowerSeries

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] {j : ℕ}

noncomputable def jacobianMatrix (F : Fin j → MvPowerSeries (Fin j) P) (a : Fin j → P) :
    Matrix (Fin j) (Fin j) P := Matrix.of fun i m => evalAt a (pairing m (F i))

noncomputable def coordinateValuation (F : Fin j → MvPowerSeries (Fin j) P) (a : Fin j → P) : Fin j → P :=
  fun i => evalAt a (F i)

theorem norm_det_le_pow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n P) {M : ℝ}
    (hM : 1 ≤ M) (h : ∀ i k, ‖A i k‖ ≤ M) : ‖A.det‖ ≤ M ^ Fintype.card n := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  have hp : ‖∏ i, A (σ i) i‖ ≤ M ^ Fintype.card n := by
    rw [norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : n, M :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = M ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact hp
  · rw [Units.neg_smul, one_smul, norm_neg]; exact hp

theorem norm_adjugate_le_pow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n P) {M : ℝ}
    (hM : 1 ≤ M) (h : ∀ i k, ‖A i k‖ ≤ M) (i k : n) :
    ‖A.adjugate i k‖ ≤ M ^ Fintype.card n := by
  rw [Matrix.adjugate_apply]
  apply norm_det_le_pow _ hM
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp [hM, zero_le_one.trans hM]
  · exact h _ _

theorem norm_inv_le (A : Matrix (Fin j) (Fin j) P) {M c : ℝ} (hM : 1 ≤ M) (hc : 0 < c)
    (h : ∀ i k, ‖A i k‖ ≤ M) (hd : c ≤ ‖A.det‖) (v : Fin j → P) {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ i, ‖A.mulVec v i‖ ≤ η) (m : Fin j) : ‖v m‖ ≤ M ^ j / c * η := by
  have hadj : A.adjugate.mulVec (A.mulVec v) = A.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : A.det * v m = ∑ i, A.adjugate m i * A.mulVec v i := by
    have := congrFun hadj m
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    rw [← this]; rfl
  have hb : ‖A.det * v m‖ ≤ M ^ j * η := by
    rw [key]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [norm_mul]
    have := norm_adjugate_le_pow A hM h m i
    rw [Fintype.card_fin] at this
    exact mul_le_mul this (hw i) (norm_nonneg _) (by positivity)
  rw [norm_mul] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc ‖v m‖ * c ≤ ‖v m‖ * ‖A.det‖ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = ‖A.det‖ * ‖v m‖ := mul_comm _ _
    _ ≤ M ^ j * η := hb

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton
