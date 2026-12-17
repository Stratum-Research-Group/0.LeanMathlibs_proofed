import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorAtBasepoint
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma admissible_zero_const {V : Fin j → series j Q} (h : IsAdmissible 0 V) (m : Fin j) : constantCoeff (V m) = 0 :=
  norm_le_zero_iff.1 (h m).2

lemma admissible_of_admissible_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) {V : Fin j → series j Q} (h : IsAdmissible 0 V) : IsAdmissible ρ V :=
  fun m => ⟨(h m).1, (h m).2.trans hρ0⟩

lemma comp_eq_subst_zero {V : Fin j → series j Q} (h : IsAdmissible 0 V) (f : series j Q) : comparison V f = subst V f :=
  comp_eq_subst (admissible_zero_const h) f

lemma constantCoeff_comp_zero {V : Fin j → series j Q} (h : IsAdmissible 0 V) {f : series j Q} (hf : IsBounded f) :
    constantCoeff (comparison V f) = constantCoeff f := by
  rw [constantCoeff_comp h le_rfl zero_lt_one hf]
  have hfun : (fun m => constantCoeff (V m)) = fun _ => (0 : Q) := funext (admissible_zero_const h)
  rw [hfun, evalAt_zero]

lemma subst_injective {W : Fin j → series j Q} (hW : IsAdmissible 0 W)
    (hsup : ∀ g : series j Q, IsBounded g → supNorm (subst W g : series j Q) = supNorm g) {x y : series j Q} (hx : IsBounded x)
    (hy : IsBounded y) (h : (subst W x : series j Q) = subst W y) : x = y := by
  have hs : (subst W (x - y) : series j Q) = 0 := by
    rw [subst_sub (hasSubst_of_constantCoeff_zero (admissible_zero_const hW)), h, sub_self]
  have hxy := hsup _ (hasBoundedCoeffs_sub hx hy)
  rw [hs, supNorm_zero] at hxy
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub hx hy) hxy.symm)

lemma norm_const_le_of_admissible_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {τ V : Fin j → series j Q}
    (hτA : IsAdmissible ρ τ) (hV : IsAdmissible 0 V) (a : Fin j) : ‖constantCoeff (comparison τ (V a))‖ ≤ ρ := by
  rw [constantCoeff_comp hτA hρ0 hρ1 ((admissible_of_admissible_zero hρ0 hV).isBounded a)]
  have hfil : filtration ρ 1 1 (V a) := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, admissible_zero_const hV a, norm_zero]
      positivity
    · have hd : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [hd, pow_zero, mul_one]
      exact (hV a).1 J
  have hev := norm_evalAt_of_mem_filtration hρ0 hρ1.le (fun m => (hτA m).2) zero_le_one hfil
  simpa using hev

theorem exists_admissible_lift {V Wt τ B' T : Fin j → series j Q} (hV : IsAdmissible 0 V) (hτ : IsAutomorphism τ) (hWt : IsAdmissible 0 Wt)
    (hsup : ∀ g : series j Q, IsBounded g → supNorm (subst Wt g : series j Q) = supNorm g) (hjW : constantCoeff (jacobian Wt) ≠ 0)
    (hinv : ∀ a, ∃ h : series j Q, IsBounded h ∧ comparison τ (V a) = subst Wt h)
    (hjac : ‖constantCoeff (comparison τ (jacobian V))‖ = ‖constantCoeff (jacobian Wt)‖)
    (hB' : ∀ m, IsBounded (B' m)) (hT : ∀ m, IsBounded (T m))
    (hB : ∀ m, comparison τ (comparison V (B' m)) = subst Wt (T m)) :
    ∃ τ' : Fin j → series j Q, IsAutomorphism τ' ∧ (∀ m, constantCoeff (τ' m) = constantCoeff (comparison τ (V m))) ∧
      ∀ m, comparison τ' (B' m) = T m := by
  choose τ' hτ'b hτ'e using hinv
  obtain ⟨ρ, hρ0, hρ1, hτA⟩ := isAdmissible_of_isAutomorphism hτ
  have hVρ := admissible_of_admissible_zero hρ0 hV
  have hint : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ' a) := by
    intro a
    have h1 : supNorm (τ' a) = supNorm (comparison τ (V a)) := by rw [hτ'e, hsup _ (hτ'b a)]
    have h2 : supNorm (comparison τ (V a)) ≤ 1 :=
      (supNorm_comp_le hτA hρ0 hρ1.le (hVρ.isBounded a)).trans (supNorm_le zero_le_one (hV a).1)
    exact fun I => (norm_coeff_le_supNorm (hτ'b a) I).trans (h1 ▸ h2)
  have hc : ∀ a, constantCoeff (τ' a) = constantCoeff (comparison τ (V a)) := by
    intro a
    rw [hτ'e, ← comp_eq_subst_zero hWt, constantCoeff_comp_zero hWt (hτ'b a)]
  have hjeq : comparison τ (jacobian V) * jacobian τ = comparison Wt (jacobian τ') * jacobian Wt := by
    rw [← jacobian_comp hτA hVρ hρ0 hρ1, ← jacobian_comp_isBounded (admissible_of_admissible_zero hρ0 hWt) hτ'b hρ0 hρ1]
    congr 1
    funext a
    rw [comp_eq_subst_zero hWt, ← hτ'e]
  have hjτ' : ‖constantCoeff (jacobian τ')‖ = 1 := by
    have hn := congrArg (fun x => ‖constantCoeff x‖) hjeq
    simp only [map_mul, norm_mul] at hn
    rw [hjac, hτ.2, mul_one, constantCoeff_comp_zero hWt (isBounded_jacobian hτ'b)] at hn
    have hpos : 0 < ‖constantCoeff (jacobian Wt)‖ := norm_pos_iff.2 hjW
    have h2 : (‖constantCoeff (jacobian τ')‖ - 1) * ‖constantCoeff (jacobian Wt)‖ = 0 := by
      rw [sub_mul, one_mul]
      linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · exact absurd h hpos.ne'
  have hτ'A : IsAutomorphism τ' := ⟨fun a => ⟨hint a, by
    rw [hc]
    exact (norm_const_le_of_admissible_zero hρ0 hρ1 hτA hV a).trans_lt hρ1⟩, hjτ'⟩
  refine ⟨τ', hτ'A, hc, fun m => ?_⟩
  obtain ⟨ρ', hρ'0, hρ'1, hτ'A'⟩ := isAdmissible_of_isAutomorphism hτ'A
  have hr0 : 0 ≤ max ρ ρ' := le_max_of_le_left hρ0
  have hr1 : max ρ ρ' < 1 := max_lt hρ1 hρ'1
  apply subst_injective hWt hsup (hasBoundedCoeffs_comp hτ'A' hρ'0 hρ'1.le (hB' m)) (hT m)
  rw [← hB, ← comp_eq_subst_zero hWt,
    comp_comp (admissible_of_admissible_zero hr0 hWt) (isAdmissible_mono hτ'A' (le_max_right ρ ρ')) hr0 hr1 (hB' m),
    comp_comp (isAdmissible_mono hτA (le_max_left ρ ρ')) (isAdmissible_mono hVρ (le_max_left ρ ρ')) hr0 hr1 (hB' m)]
  congr 1
  funext a
  rw [comp_eq_subst_zero hWt, ← hτ'e]

theorem isLocallyConstant_jacobian_of_subst {β β' w : Fin j → series j Q} (hβ' : ∀ m, IsBounded (β' m)) (hw : IsAdmissible 0 w)
    (hwq : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian w)) (hsup : ∀ g : series j Q, IsBounded g → supNorm (subst w g : series j Q) = supNorm g)
    (hβeq : ∀ m, β m = subst w (β' m)) (hjβ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β') := by
  have hfun : β = fun a => comparison w (β' a) := funext fun a => by rw [hβeq, comp_eq_subst_zero hw]
  have hj : jacobian β = comparison w (jacobian β') * jacobian w := by
    rw [hfun]
    exact jacobian_comp_isBounded (admissible_of_admissible_zero le_rfl hw) hβ' le_rfl zero_lt_one
  have hb' : IsBounded (jacobian β') := isBounded_jacobian hβ'
  have hbc : IsBounded (comparison w (jacobian β')) := hasBoundedCoeffs_comp (admissible_of_admissible_zero le_rfl hw) le_rfl zero_le_one hb'
  have hs1 : supNorm (jacobian β) = supNorm (jacobian β') * ‖constantCoeff (jacobian w)‖ := by
    rw [hj, supNorm_mul hbc ⟨_, hwq.2⟩, comp_eq_subst_zero hw, hsup _ hb', supNorm_const hwq]
  have hc1 : constantCoeff (jacobian β) = constantCoeff (jacobian β') * constantCoeff (jacobian w) := by
    rw [hj, map_mul, constantCoeff_comp_zero hw hb']
  have hpos : 0 < ‖constantCoeff (jacobian w)‖ := norm_pos_iff.2 hwq.1
  have hne : constantCoeff (jacobian β') ≠ 0 := by
    intro h
    apply hjβ.1
    rw [hc1, h, zero_mul]
  have heq : supNorm (jacobian β') = ‖constantCoeff (jacobian β')‖ := by
    have h := supNorm_const hjβ
    rw [hs1, hc1, norm_mul] at h
    exact mul_right_cancel₀ hpos.ne' h
  exact ⟨hne, fun I => (norm_coeff_le_supNorm hb' I).trans heq.le⟩

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility
