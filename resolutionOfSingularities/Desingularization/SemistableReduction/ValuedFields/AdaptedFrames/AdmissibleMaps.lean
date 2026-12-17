import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SameBlockSupNorm
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)

lemma norm_coeff_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : series j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (map i f)‖ = ‖coeff I f‖ := by rw [coeff_map, hi]

lemma supNorm_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : series j P) : supNorm (map i f) = supNorm f := by
  unfold supNorm; congr 1; ext I; exact norm_coeff_map i hi f I

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_evalAt_constant {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) {a : Fin j → P} (ha : IsInDomain a) :
    ‖evalAt a f‖ = ‖constantCoeff f‖ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hb : IsBounded f := ⟨_, hf.2⟩
  have hc0 : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have hfil : filtration ρ ‖constantCoeff f‖ 1 (f - C (constantCoeff f)) := by
    intro J
    rw [map_sub, coeff_C]
    by_cases hJ : J = 0
    · subst hJ; simp [coeff_zero_eq_constantCoeff_apply]; positivity
    · rw [if_neg hJ, sub_zero]
      have : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [this, pow_zero, mul_one]; exact hf.2 J
  have h1 := norm_evalAt_of_mem_filtration hρ0 hρ1.le hρ (norm_nonneg _) hfil
  rw [eval_sub ha hb (hasBoundedCoeffs_C _), eval_C, pow_one] at h1
  have hlt : ‖evalAt a f - constantCoeff f‖ < ‖constantCoeff f‖ :=
    lt_of_le_of_lt h1 (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := evalAt a f - constantCoeff f)
    (y := constantCoeff f) hlt.ne
  rw [sub_add_cancel] at this
  rw [this, max_eq_right hlt.le]

theorem hasBoundedCoeffs_jacobian_comp {ρ : ℝ} {τ : Fin j → series j P} {σ' : Fin j → series j P} (hτ : IsAdmissible ρ τ)
    (hσ : ∀ a, IsBounded (σ' a)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    jacobian (fun a => comparison τ (σ' a)) = comparison τ (jacobian σ') * jacobian τ := by
  have hent : (Matrix.of fun a b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (comparison τ (σ' a))) =
      (Matrix.of fun a c => comparison τ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing c (σ' a))) * Matrix.of fun c b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, pderiv_comp hτ hρ0 hρ1 (hσ a)]
    rfl
  unfold jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (bounded (Fin j) P) :=
    Matrix.of fun a c => ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing c (σ' a), isBounded_pderiv (hσ a) c⟩
  have h1 : (Matrix.of fun a c => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing c (σ' a)).det = (bounded (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  show _ = comparisonHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]; rfl

lemma hasBoundedCoeffs_jacobian {σ' : Fin j → series j P} (hσ : ∀ a, IsBounded (σ' a)) : IsBounded (jacobian σ') := by
  unfold jacobian; rw [Matrix.det_apply]
  exact hasBoundedCoeffs_sum _ _ fun s _ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> rw [h]
    · rw [one_smul]; exact hasBoundedCoeffs_prod _ _ fun a _ => isBounded_pderiv (hσ _) _
    · rw [Units.neg_smul, one_smul]; exact hasBoundedCoeffs_neg (hasBoundedCoeffs_prod _ _ fun a _ => isBounded_pderiv (hσ _) _)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j P) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C c : series j P) := fun I => by
  classical
  rw [coeff_C]; split_ifs
  · exact hc
  · simp

lemma hasIntegralCoeffs_sub {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f - g) := fun I => by
  rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (by rw [norm_neg]; exact hg I))

lemma filtration_of_constantCoeff_eq_zero {h : series j P} (hh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral h) (h0 : constantCoeff h = 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    filtration ρ 1 1 h := fun J => by
  by_cases hJ : J = 0
  · subst hJ; rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]; positivity
  · have h1 : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    have : 1 - J.degree = 0 := by omega
    rw [this, pow_zero, mul_one]; exact hh J

variable [CompleteSpace P]

lemma norm_constantCoeff_comp {τ : Fin j → series j P} {ρ : ℝ} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) (h1 : ‖constantCoeff g‖ = 1) : ‖constantCoeff (comparison τ g)‖ = 1 := by
  set g0 := constantCoeff g with hg0
  have hh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (g - C g0) := hasIntegralCoeffs_sub hg (hasIntegralCoeffs_C h1.le)
  have e : comparison τ g = C g0 + comparison τ (g - C g0) := by
    conv_lhs => rw [show g = C g0 + (g - C g0) by ring]
    rw [comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_C _) ⟨1, hh⟩, comp_C]
  have hsmall : ‖constantCoeff (comparison τ (g - C g0))‖ ≤ ρ := by
    have := mem_filtration_comp hτ hρ0 hρ1.le zero_le_one
      (filtration_of_constantCoeff_eq_zero hh (by rw [map_sub, constantCoeff_C, hg0, sub_self]) hρ0) 0
    simpa [coeff_zero_eq_constantCoeff_apply] using this
  rw [e, map_add, constantCoeff_C, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, h1]
  · exact max_eq_left (hsmall.trans hρ1.le)
  · rw [h1]; exact (hsmall.trans_lt hρ1).ne'

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
