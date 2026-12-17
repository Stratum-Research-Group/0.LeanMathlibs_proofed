import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PurelyInseparableSubstitution
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
theorem finsupp_prod_zero_pow {γ M : Type*} [CommMonoidWithZero M] [DecidableEq γ] (y : γ →₀ ℕ) :
    y.prod (fun _ n => (0 : M) ^ n) = if y = 0 then 1 else 0 := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [if_neg hy]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hy
    exact Finset.prod_eq_zero hi (zero_pow (Finsupp.mem_support_iff.1 hi))

theorem finsupp_prod_const_pow {γ : Type*} (r : ℝ) (y : γ →₀ ℕ) : y.prod (fun _ n => r ^ n) = r ^ y.degree := by
  simp [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
end

section
variable {R : Type u} [CommRing R] {α β : Type}

noncomputable def zeroLeftVariables (α β : Type) (R : Type u) [CommRing R] : α ⊕ β → MvPowerSeries β R :=
  Sum.elim (fun _ => 0) (fun j => X j)

theorem hasSubst_zeroLeftVariables [Finite α] [Finite β] : HasSubst (zeroLeftVariables α β R) :=
  hasSubst_of_constantCoeff_zero fun s => by cases s <;> simp [zeroLeftVariables]

open Classical in
theorem coeff_subst_zeroLeftVariables [Finite α] [Finite β] (G : MvPowerSeries (α ⊕ β) R) (e : β →₀ ℕ) :
    coeff e (subst (zeroLeftVariables α β R) G) = coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, e)) G := by
  have hp : ∀ d : (α ⊕ β) →₀ ℕ, d.prod (fun s n => (zeroLeftVariables α β R s) ^ n) =
      (if (sumExponentSplit d).1 = 0 then 1 else 0) * monomial (sumExponentSplit d).2 1 := by
    intro d
    conv_lhs => rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d]
    show ((sumExponentSplit d).1.sumElim (sumExponentSplit d).2).prod _ = _
    rw [Finsupp.prod_sumElim]
    simp only [Function.comp_def, zeroLeftVariables, Sum.elim_inl, Sum.elim_inr]
    rw [finsupp_prod_X_pow_eq_monomial, finsupp_prod_zero_pow]
  rw [coeff_subst hasSubst_zeroLeftVariables, finsum_eq_single _ (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, e))]
  · rw [hp, sumExponentSplit_symm_apply, if_pos rfl, one_mul, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    rw [hp]
    by_cases h1 : (sumExponentSplit d).1 = 0
    · have h2 : (sumExponentSplit d).2 ≠ e := by
        intro h2; apply hd
        rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d]
        show Finsupp.sumFinsuppEquivProdFinsupp.symm (sumExponentSplit d) = _
        rw [← h1, ← h2]
      rw [if_pos h1, one_mul, coeff_monomial, if_neg (Ne.symm h2), smul_zero]
    · rw [if_neg h1, zero_mul, map_zero, smul_zero]

theorem coeff_smul_subst_zero_X_pow [Finite α] [Finite β] (Q : ℕ) (hQ : Q ≠ 0) (G : MvPowerSeries (α ⊕ β) R) (e : β →₀ ℕ) :
    coeff (Q • e) (subst (Sum.elim (fun _ => (0 : MvPowerSeries β R)) (fun j => X j ^ Q)) G) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, e)) G := by
  have : (Sum.elim (fun _ => (0 : MvPowerSeries β R)) (fun j => X j ^ Q)) =
      fun s => expand Q hQ (zeroLeftVariables α β R s) := by
    funext s; cases s <;> simp [zeroLeftVariables, expand_X]
  rw [this, ← expand_subst Q hQ hasSubst_zeroLeftVariables, coeff_expand_smul, coeff_subst_zeroLeftVariables]

end

section
open Classical in
theorem radiusPow_sumElim_zero {α β : Type} (r : ℝ) (d : (α ⊕ β) →₀ ℕ) :
    radiusPow (Sum.elim (fun _ => (0 : ℝ)) fun _ => r) d = (if (sumExponentSplit d).1 = 0 then 1 else 0) * r ^ (sumExponentSplit d).2.degree := by
  classical
  unfold radiusPow
  conv_lhs => rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d]
  show ((sumExponentSplit d).1.sumElim (sumExponentSplit d).2).prod _ = _
  rw [Finsupp.prod_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [finsupp_prod_zero_pow, finsupp_prod_const_pow]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
