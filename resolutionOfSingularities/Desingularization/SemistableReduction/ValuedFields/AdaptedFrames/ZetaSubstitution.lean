import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionOrder
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange

section
variable {P : Type u} [Field P] {n j : ℕ}

noncomputable def rho (hj : j ≤ n) : Fin n → MvPowerSeries (Fin j) P :=
  fun l => if h : (l : ℕ) < j then X ⟨l, h⟩ else 0

lemma rho_const (hj : j ≤ n) (l : Fin n) : constantCoeff (rho (P := P) hj l) = 0 := by
  unfold rho
  split_ifs <;> simp

lemma hasSubst_rho (hj : j ≤ n) : HasSubst (rho (P := P) hj) :=
  hasSubst_of_constantCoeff_zero (rho_const hj)

lemma hasSubst_shift_X (hj : j ≤ n) :
    HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X (R := P) _)

noncomputable def zeta (hj : j ≤ n) : Fin n → MvPowerSeries (Fin n) P :=
  fun l => subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (rho (P := P) hj l)

lemma zeta_const (hj : j ≤ n) (l : Fin n) : constantCoeff (zeta (P := P) hj l) = 0 := by
  unfold zeta
  exact constantCoeff_subst_eq_zero (hasSubst_shift_X (P := P) hj)
    (fun m => constantCoeff_X (R := P) _) (rho_const hj l)

lemma hasSubst_zeta (hj : j ≤ n) : HasSubst (zeta (P := P) hj) :=
  hasSubst_of_constantCoeff_zero (zeta_const hj)

lemma subst_zeta (hj : j ≤ n) (g : MvPowerSeries (Fin n) P) :
    subst (zeta hj) g = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (subst (rho (P := P) hj) g) := by
  rw [subst_comp_subst_apply (hasSubst_rho (P := P) hj) (hasSubst_shift_X (P := P) hj)]
  rfl

lemma zeta_castLE (hj : j ≤ n) (m : Fin j) :
    zeta (P := P) hj (Fin.castLE hj m) = X (Fin.castLE hj m) := by
  have hr : rho (P := P) hj (Fin.castLE hj m) = X m := by
    unfold rho
    rw [dif_pos (by simp)]
    rfl
  rw [zeta, hr, subst_X (hasSubst_shift_X (P := P) hj)]

lemma subst_zeta_shift (hj : j ≤ n) (f : MvPowerSeries (Fin j) P) :
    subst (zeta hj) (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f) =
      subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f := by
  rw [subst_comp_subst_apply (hasSubst_shift_X (P := P) hj) (hasSubst_zeta (P := P) hj)]
  congr 1
  funext m
  rw [subst_X (hasSubst_zeta (P := P) hj), zeta_castLE]

theorem base_of_subst (hj : j ≤ n) (β β' : Fin j → MvPowerSeries (Fin j) P)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0)
    (τ : Fin n → MvPowerSeries (Fin n) P) (h0 : ∀ m, constantCoeff (τ m) = 0)
    (h : ∀ i, subst τ (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β i)) =
      subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β' i)) (i : Fin j) :
    τ (Fin.castLE hj i) = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (subst (rho (P := P) hj) (τ (Fin.castLE hj i))) := by
  have hτ : HasSubst τ := hasSubst_of_constantCoeff_zero h0
  set A : Fin j → MvPowerSeries (Fin n) P := fun m => τ (Fin.castLE hj m) with hA
  have hA0 : ∀ m, constantCoeff (A m) = 0 := fun m => h0 _
  have hsA : HasSubst A := hasSubst_of_constantCoeff_zero hA0
  have hcomp : ∀ i, subst τ (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β i)) =
      subst A (β i) := fun i => by
    rw [subst_comp_subst_apply (hasSubst_shift_X (P := P) hj) hτ]
    congr 1
    funext m
    rw [subst_X hτ]
  set B : Fin j → MvPowerSeries (Fin n) P := fun m => subst (zeta hj) (A m) with hB
  have hB0 : ∀ m, constantCoeff (B m) = 0 := fun m =>
    constantCoeff_subst_eq_zero (hasSubst_zeta (P := P) hj) (zeta_const hj) (hA0 m)
  have hBA : ∀ i, subst B (β i) = subst A (β i) := fun i => by
    rw [hB, ← subst_comp_subst_apply hsA (hasSubst_zeta (P := P) hj), ← hcomp, h, subst_zeta_shift]
  have hEq := eq_of_subst_eq β hdet hB0 hA0 hBA
  have hi := congrFun hEq i
  rw [← subst_zeta]
  exact hi.symm

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison
