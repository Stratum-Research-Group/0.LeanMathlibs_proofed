import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.InverseApproximation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem eval_subst {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    {x : Fin j → P} (hx : IsInDomain x) {g : series j P} (hg : IsBounded g) :
    evalAt x (subst w g) = evalAt (fun m => evalAt x (w m)) g := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius hx
  have hA : IsAdmissible ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact h0⟩
  rw [← comp_eq_subst (fun m => (hw m).2), evalAt_comp hA h0 h1 hr hg]

theorem mem_subst {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    {x : Fin j → P} (hx : IsInDomain x) : IsInDomain (fun m => evalAt x (w m)) := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius hx
  have hA : IsAdmissible ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact h0⟩
  exact fun m => (norm_evalAt_le hA h0 h1.le hr m).trans_lt h1

theorem automorphism_preimage {v : Fin j → series j P} (hv : HullDynamics.autIdentityComponent v) {h : series j P} (hh : IsBounded h) :
    ∃ h' : series j P, IsBounded h' ∧ h = subst v h' := by
  obtain ⟨σ', hσ, h1, -⟩ := isAutomorphism_inv hv.1
  obtain ⟨ρ1, a0, a1, hA1⟩ := isAdmissible_of_isAutomorphism hv.1
  obtain ⟨ρ2, b0, b1, hA2⟩ := isAdmissible_of_isAutomorphism hσ
  have hA1' := isAdmissible_mono hA1 (le_max_left ρ1 ρ2)
  have hA2' := isAdmissible_mono hA2 (le_max_right ρ1 ρ2)
  have m0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left a0
  have m1 : max ρ1 ρ2 < 1 := max_lt a1 b1
  refine ⟨GlobalFrames.comparison σ' h, hasBoundedCoeffs_comp hA2' m0 m1.le hh, ?_⟩
  rw [← comp_eq_subst hv.2, comp_comp hA1' hA2' m0 m1 hh]
  simp only [h1]
  exact (comp_X_eq_self h).symm

theorem isIntegral_rootPoly (p : ℕ) [hp : Fact p.Prime] (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (m : Fin j) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (HullDynamics.artinSchreier p a π m) := by
  classical
  intro I
  unfold HullDynamics.artinSchreier
  have hX : ∀ (m' : Fin j) (J : Fin j →₀ ℕ), ‖coeff J (X m' : series j P)‖ ≤ 1 := by
    intro m' J; rw [coeff_X]; split_ifs <;> simp
  split_ifs with h
  · subst h
    rw [map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [X_pow_eq, coeff_monomial]; split_ifs <;> simp
    · rw [norm_neg, coeff_C_mul, norm_mul, norm_pow]
      calc ‖π‖ ^ (p - 1) * ‖coeff I (X m : series j P)‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hπ.le) (hX m I) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · exact hX m I

theorem constantCoeff_basicSubst (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) (m : Fin j) :
    constantCoeff (HullDynamics.artinSchreier p a π m) = 0 := by
  unfold HullDynamics.artinSchreier; split_ifs
  · simp [hp.out.ne_zero]
  · simp

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion
