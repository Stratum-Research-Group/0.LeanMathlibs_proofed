import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FieldTranslation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : ChartDatum p η t j hj .top} {U : UnitData k p η j}
  (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def evalTaylor [CompleteSpace P] (hK : Y.Kj = U.K') (z : Fin j → P) (hz : IsInDomain z) :
    U.K' →+* P where
  toFun x := evalAt z (TorsorOverField hSt hK x)
  map_one' := by simp only [map_one]; exact eval_one z
  map_mul' x y := by simp only [map_mul]; exact eval_mul hz (hasBoundedCoeffs_fieldTranslate hSt hK _) (hasBoundedCoeffs_fieldTranslate hSt hK _)
  map_zero' := by simp only [map_zero]; exact eval_zero z
  map_add' x y := by simp only [map_add]; exact eval_add hz (hasBoundedCoeffs_fieldTranslate hSt hK _) (hasBoundedCoeffs_fieldTranslate hSt hK _)

lemma evalTranslate_apply [CompleteSpace P] (hK : Y.Kj = U.K') (z : Fin j → P) (hz : IsInDomain z) (x : U.K') :
    evalTaylor hSt hK z hz x = evalAt z (TorsorOverField hSt hK x) := rfl

theorem correction_automorphism (hU : HullDynamics.unitSubgroup.{u} p) (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ)
    {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : Induced Y U δ₀ δ) (hd : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1)
    (x : U.K') : comparison (translation hSt hK hδ₀) (TorsorOverField hSt hK x) = TorsorOverField hSt hK (residueField h x) := by
  have : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  have hra0 : 0 ≤ max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0 := le_max_right _ _
  have hra1 : max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0 < 1 := max_lt hd (by norm_num)
  have hadm := isAdmissible_automorphism hSt hK hδ₀ hd
  obtain ⟨c, hc1, hc⟩ := restrictInvariants_close h
  have hbT : ∀ y, IsBounded (TorsorOverField hSt hK y) := hasBoundedCoeffs_fieldTranslate hSt hK
  have key : ∀ b : Fin j → P, IsInDomain b →
      evalAt b (comparison (translation hSt hK hδ₀) (TorsorOverField hSt hK x)) = evalAt b (TorsorOverField hSt hK (residueField h x)) := by
    intro b hb
    obtain ⟨ρb, hρb0, hρb1, hρb⟩ := exists_radius hb
    have hadm' : IsAdmissible (max ρb (max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0)) (translation hSt hK hδ₀) := isAdmissible_mono hadm (le_max_right _ _)
    have hτb : ∀ m, evalAt b (translation hSt hK hδ₀ m) = b m + evalAt b (TorsorOverField hSt hK (actionOnField hK hδ₀ m)) := fun m => by
      show evalAt b (X m + TorsorOverField hSt hK (actionOnField hK hδ₀ m)) = _
      rw [eval_add hb (hasBoundedCoeffs_X m) (hbT _), eval_X]
    have hτb_le : ∀ m, ‖evalAt b (translation hSt hK hδ₀ m) - b m‖ ≤ max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0 := fun m => by
      rw [hτb, add_sub_cancel_left]
      exact (norm_eval_le (fun m => (hb m).le) _ (hbT _)).trans
        (by rw [supNorm_fieldTranslate]; exact norm_coeff_invariants_le hK hδ₀ m)
    have hτbD : IsInDomain (fun m => evalAt b (translation hSt hK hδ₀ m)) := fun m => by
      show ‖evalAt b (translation hSt hK hδ₀ m)‖ < 1
      have e : evalAt b (translation hSt hK hδ₀ m) = (evalAt b (translation hSt hK hδ₀ m) - b m) + b m := by ring
      rw [e]
      exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ((hτb_le m).trans_lt hra1) (hb m))
    rw [evalAt_comp hadm' (le_max_of_le_left hρb0) (max_lt hρb1 hra1)
      (fun m => (hρb m).trans (le_max_left _ _)) (hbT x)]
    have hφn : ∀ y, ‖((evalTaylor hSt hK b hb).comp (residueField h)) y‖ ≤ ‖y‖ := fun y => by
      show ‖evalAt b (TorsorOverField hSt hK (residueField h y))‖ ≤ _
      exact (norm_eval_le (fun m => (hb m).le) _ (hbT _)).trans (by rw [supNorm_fieldTranslate, restrictInvariants_norm])
    have hclose : ∀ y, ‖evalTaylor hSt hK _ hτbD y - ((evalTaylor hSt hK b hb).comp (residueField h)) y‖ ≤
        max (max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0) c * ‖y‖ := fun y => by
      show ‖evalAt (fun m => evalAt b (translation hSt hK hδ₀ m)) (TorsorOverField hSt hK y) -
        evalAt b (TorsorOverField hSt hK (residueField h y))‖ ≤ _
      have e : evalAt (fun m => evalAt b (translation hSt hK hδ₀ m)) (TorsorOverField hSt hK y) -
          evalAt b (TorsorOverField hSt hK (residueField h y)) =
          (evalAt (fun m => evalAt b (translation hSt hK hδ₀ m)) (TorsorOverField hSt hK y) - evalAt b (TorsorOverField hSt hK y)) +
          (evalAt b (TorsorOverField hSt hK y) - evalAt b (TorsorOverField hSt hK (residueField h y))) := by ring
      rw [e]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (evalAt_sub_evalAt hτbD hb hra0 hτb_le (hbT y)).trans ?_
        rw [supNorm_fieldTranslate]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · rw [← eval_sub hb (hbT _) (hbT _), ← map_sub]
        refine (norm_eval_le (fun m => (hb m).le) _ (hbT _)).trans ?_
        rw [supNorm_fieldTranslate, norm_sub_rev]
        exact (hc y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hagree : ∀ i, evalTaylor hSt hK _ hτbD (unitOverField hK i) = ((evalTaylor hSt hK b hb).comp (residueField h)) (unitOverField hK i) := by
      intro i
      show evalAt (fun m => evalAt b (translation hSt hK hδ₀ m)) (TorsorOverField hSt hK (unitOverField hK i)) =
        evalAt b (TorsorOverField hSt hK (residueField h (unitOverField hK i)))
      have hT : TorsorOverField hSt hK (unitOverField hK i) = C (Y.uj i : P) + X i := by
        rw [fieldTranslate_apply hSt hK _ ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ rfl, translate_unit hSt i]
      rw [restrictInvariants_unit hK h hδ₀ hi, map_add, hT, eval_add hτbD (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X i), eval_C, eval_X,
        eval_add hb (hasBoundedCoeffs_add (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X i)) (hbT _), eval_add hb (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X i),
        eval_C, eval_X, hτb]
      ring
    have := (hU U.K' (Fin j) (unitOverField hK) (pullback_unit hK) P ((evalTaylor hSt hK b hb).comp (residueField h)) hφn).1
      (evalTaylor hSt hK _ hτbD) _ (max_lt hra1 hc1) hclose hagree
    exact congrArg (fun φ : U.K' →+* P => φ x) this
  have hb1 : IsBounded (comparison (translation hSt hK hδ₀) (TorsorOverField hSt hK x)) := hasBoundedCoeffs_comp hadm hra0 hra1.le (hbT x)
  exact sub_eq_zero.1 (eq_zero_of_forall_evalAt_eq_zero_of_large Y.T.big (hasBoundedCoeffs_sub hb1 (hbT _)) fun b hb => by
    rw [eval_sub hb hb1 (hbT _), key b hb, sub_self])

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
