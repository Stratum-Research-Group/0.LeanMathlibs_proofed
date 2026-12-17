import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BoundedSeriesJacobian
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ChainRule
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def shift (a : Fin j → P) : Fin j → GlobalFrames.series j P := fun l => C (a l) + X l

lemma isIntegral_C_add {a : P} (ha : ‖a‖ ≤ 1) {τ : GlobalFrames.series j P} (hτ : GlobalFrames.IsIntegral τ)
    (h0 : constantCoeff τ = 0) : GlobalFrames.IsIntegral (C a + τ) := by
  classical
  intro I
  rw [map_add, coeff_C]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply, h0, add_zero]
    exact ha
  · rw [if_neg hI, zero_add]
    exact hτ I

lemma isIntegral_X (l : Fin j) : GlobalFrames.IsIntegral (X l : GlobalFrames.series j P) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma isAdmissible_shift {a : Fin j → P} {ρ : ℝ} (ha : ∀ m, ‖a m‖ ≤ ρ) (hρ1 : ρ ≤ 1) : IsAdmissible ρ (shift a) := fun m =>
  ⟨isIntegral_C_add ((ha m).trans hρ1) (isIntegral_X m) (constantCoeff_X m), by simp [shift, ha m]⟩

lemma constantCoeff_comp (τ : Fin j → GlobalFrames.series j P) (f : GlobalFrames.series j P) :
    constantCoeff (GlobalFrames.comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, eval_eq_tsum]
  congr 1
  ext I
  congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [monomialSet, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

lemma constantCoeff_comp_shift (a : Fin j → P) (f : GlobalFrames.series j P) :
    constantCoeff (GlobalFrames.comparison (shift a) f) = evalAt a f := by
  rw [constantCoeff_comp]
  simp [shift]

variable [CompleteSpace P]

lemma coeff_one_comp_shift {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {f : GlobalFrames.series j P} (hf : IsBounded f)
    (b : Fin j) : coeff (Finsupp.single b 1) (GlobalFrames.comparison (shift a) f) = evalAt a (pairing b f) := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hs : ∀ c, pairing b (shift a c) = pairing b (X c) := fun c => partialDeriv_C_add b (a c) (X c)
  rw [← constantCoeff_partialDeriv, pderiv_comp (isAdmissible_shift hρ hρ1.le) hρ0 hρ1 hf b, map_sum, Finset.sum_eq_single b]
  · rw [map_mul, constantCoeff_comp_shift, hs, constantCoeff_partialDeriv, coeff_X, if_pos rfl, mul_one]
  · intro c _ hcb
    rw [map_mul, hs, constantCoeff_partialDeriv, coeff_X, if_neg, mul_zero]
    intro h
    exact hcb (Finsupp.single_left_injective one_ne_zero h).symm
  · intro h
    exact absurd (Finset.mem_univ b) h

lemma comp_C_add_X {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (c : P) (l : Fin j) : GlobalFrames.comparison τ (C c + X l) = C c + τ l := by
  rw [comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_C c) (hasBoundedCoeffs_X l), comp_C, comp_X]

lemma subst_comp_shift {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {τ : Fin j → GlobalFrames.series j P}
    (hτ : ∀ l, GlobalFrames.IsIntegral (τ l)) (h0 : ∀ l, constantCoeff (τ l) = 0) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    subst τ (GlobalFrames.comparison (shift a) f) = GlobalFrames.comparison (fun l => C (a l) + τ l) f := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hA : IsAdmissible ρ τ := fun l => ⟨hτ l, by rw [h0 l, norm_zero]; exact hρ0⟩
  rw [← comp_eq_subst h0, comp_comp hA (isAdmissible_shift hρ hρ1.le) hρ0 hρ1 hf]
  congr 1
  funext l
  exact comp_C_add_X hA hρ0 hρ1 (a l) l

end

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem coeff_le_of_points {j : ℕ} (hP : LargeAction k P) {f : GlobalFrames.series j P} (hf : IsBounded f) {c : ℝ}
    (h : ∀ a : Fin j → P, GlobalFrames.IsInDomain a → ‖evalAt a f‖ ≤ c) (I : Fin j →₀ ℕ) : ‖coeff I f‖ ≤ c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hgt⟩ := exists_point_gt_of_large hP hf (lt_of_lt_of_le hlt (norm_coeff_le_supNorm hf I))
  exact absurd (h a ha) (not_le.2 hgt)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism
