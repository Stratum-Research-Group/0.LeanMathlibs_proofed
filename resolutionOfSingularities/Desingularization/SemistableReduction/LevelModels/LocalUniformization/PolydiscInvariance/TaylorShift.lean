import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoefficientsInSecondVariables
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {R : Type u} [CommRing R] {σ : Type}

noncomputable def taylorShiftSubst (σ : Type) (R : Type u) [CommRing R] : σ → MvPowerSeries (σ ⊕ σ) R :=
  fun i => X (Sum.inl i) + X (Sum.inr i)

theorem hasSubst_taylorShiftSubst [Finite σ] : HasSubst (taylorShiftSubst σ R) :=
  hasSubst_of_constantCoeff_zero fun s => by simp [taylorShiftSubst]

noncomputable def taylorShift [Finite σ] (F : MvPowerSeries σ R) : MvPowerSeries (σ ⊕ σ) R := subst (taylorShiftSubst σ R) F

theorem taylorShift_mul [Finite σ] (F G : MvPowerSeries σ R) : taylorShift (F * G) = taylorShift F * taylorShift G :=
  subst_mul hasSubst_taylorShiftSubst F G

theorem taylorShift_add [Finite σ] (F G : MvPowerSeries σ R) : taylorShift (F + G) = taylorShift F + taylorShift G :=
  subst_add hasSubst_taylorShiftSubst F G

theorem taylorShift_C [Finite σ] (f : R) : taylorShift (C f : MvPowerSeries σ R) = C f := subst_C f

theorem taylorShift_one [Finite σ] : taylorShift (1 : MvPowerSeries σ R) = 1 := by
  simpa using taylorShift_C (σ := σ) (1 : R)

theorem taylorShift_X [Finite σ] (i : σ) : taylorShift (X i : MvPowerSeries σ R) = X (Sum.inl i) + X (Sum.inr i) :=
  subst_X hasSubst_taylorShiftSubst i

theorem coeffInSecond_taylorShift_zero [Finite σ] (F : MvPowerSeries σ R) : coeffInSecond (taylorShift F) 0 = F := by
  ext e
  rw [coeff_coeffInSecond, ← coeff_subst_substSecondZero, taylorShift, subst_comp_subst_apply hasSubst_taylorShiftSubst hasSubst_substSecondZero]
  have : (fun s => subst (substSecondZero σ R) (taylorShiftSubst σ R s)) = (X : σ → MvPowerSeries σ R) := by
    funext s
    simp only [taylorShiftSubst]
    rw [subst_add hasSubst_substSecondZero, subst_X hasSubst_substSecondZero, subst_X hasSubst_substSecondZero]
    simp [substSecondZero]
  rw [this, subst_self]; rfl

open Classical in
theorem coeffInSecond_C (f : R) (m : σ →₀ ℕ) :
    coeffInSecond (C f : MvPowerSeries (σ ⊕ σ) R) m = if m = 0 then C f else 0 := by
  ext d
  rw [coeff_coeffInSecond, coeff_C]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, coeff_C]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [if_neg hd, if_neg]
      intro h; apply hd
      have := congrArg (fun x => (sumExponentSplit x).1) h
      simpa [sumExponentSplit_symm_apply] using this
  · rw [if_neg hm, map_zero, if_neg]
    intro h; apply hm
    have := congrArg (fun x => (sumExponentSplit x).2) h
    simpa [sumExponentSplit_symm_apply] using this

open Classical in
theorem coeffInSecond_X_inl (i : σ) (m : σ →₀ ℕ) :
    coeffInSecond (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) R) m = if m = 0 then X i else 0 := by
  ext d
  rw [coeff_coeffInSecond, coeff_X]
  have key : Finsupp.sumFinsuppEquivProdFinsupp.symm (d, m) = Finsupp.single (Sum.inl i) 1 ↔
      d = Finsupp.single i 1 ∧ m = 0 := by
    constructor
    · intro h
      have h' := congrArg sumExponentSplit h
      rw [sumExponentSplit_symm_apply] at h'
      have e1 : (sumExponentSplit (Finsupp.single (Sum.inl i) 1 : (σ ⊕ σ) →₀ ℕ)) = (Finsupp.single i 1, 0) := by
        ext j <;> simp [Finsupp.single_apply]
      rw [e1] at h'
      exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · rintro ⟨rfl, rfl⟩
      apply Finsupp.sumFinsuppEquivProdFinsupp.injective
      rw [Equiv.apply_symm_apply]
      ext j <;> simp [Finsupp.single_apply]
  by_cases hm : m = 0
  · rw [if_pos hm, coeff_X]
    by_cases hd : d = Finsupp.single i 1
    · rw [if_pos hd, if_pos (key.2 ⟨hd, hm⟩)]
    · rw [if_neg hd, if_neg (fun h => hd (key.1 h).1)]
  · rw [if_neg hm, map_zero, if_neg (fun h => hm (key.1 h).2)]

open Classical in
theorem coeffInSecond_X_inr (i : σ) (m : σ →₀ ℕ) :
    coeffInSecond (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ) R) m = if m = Finsupp.single i 1 then 1 else 0 := by
  ext d
  rw [coeff_coeffInSecond, coeff_X]
  have key : Finsupp.sumFinsuppEquivProdFinsupp.symm (d, m) = Finsupp.single (Sum.inr i) 1 ↔
      d = 0 ∧ m = Finsupp.single i 1 := by
    constructor
    · intro h
      have h' := congrArg sumExponentSplit h
      rw [sumExponentSplit_symm_apply] at h'
      have e1 : (sumExponentSplit (Finsupp.single (Sum.inr i) 1 : (σ ⊕ σ) →₀ ℕ)) = (0, Finsupp.single i 1) := by
        ext j <;> simp [Finsupp.single_apply]
      rw [e1] at h'
      exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · rintro ⟨rfl, rfl⟩
      apply Finsupp.sumFinsuppEquivProdFinsupp.injective
      rw [Equiv.apply_symm_apply]
      ext j <;> simp [Finsupp.single_apply]
  by_cases hm : m = Finsupp.single i 1
  · rw [if_pos hm, coeff_one]
    by_cases hd : d = 0
    · rw [if_pos hd, if_pos (key.2 ⟨hd, hm⟩)]
    · rw [if_neg hd, if_neg (fun h => hd (key.1 h).1)]
  · rw [if_neg hm, map_zero, if_neg (fun h => hm (key.1 h).2)]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
