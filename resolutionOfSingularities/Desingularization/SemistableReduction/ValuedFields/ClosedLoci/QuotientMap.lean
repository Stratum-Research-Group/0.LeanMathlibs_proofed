import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)

lemma norm_coeff_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : series j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (map i f)‖ = ‖coeff I f‖ := by rw [coeff_map, hi]

lemma isBounded_map (hi : ∀ x, ‖i x‖ = ‖x‖) {f : series j P} (hf : IsBounded f) : IsBounded (map i f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [norm_coeff_map i hi]; exact hC I⟩

lemma isIntegral_map (hi : ∀ x, ‖i x‖ = ‖x‖) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map i f) :=
  fun I => by rw [norm_coeff_map i hi]; exact hf I

lemma supNorm_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : series j P) : supNorm (map i f) = supNorm f := by
  unfold supNorm
  congr 1
  ext I
  exact norm_coeff_map i hi f I

lemma map_monomials (τ : Fin j → series j P) (I : Fin j →₀ ℕ) :
    map i (monomialSet τ I) = monomialSet (fun m => map i (τ m)) I := by
  unfold monomialSet Finsupp.prod
  rw [map_prod]
  simp only [map_pow]

lemma map_partialDeriv (b : Fin j) (f : series j P) : map i (pairing b f) = pairing b (map i f) := by
  ext I
  rw [coeff_map, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, coeff_map, map_mul, map_natCast]

lemma map_jacobian (τ : Fin j → series j P) : map i (jacobian τ) = jacobian fun m => map i (τ m) := by
  unfold jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, map_partialDeriv]

lemma isAdmissible_map (hi : ∀ x, ‖i x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → series j P} (h : IsAdmissible ρ τ) :
    IsAdmissible ρ fun m => map i (τ m) := fun m =>
  ⟨isIntegral_map i hi (h m).1, by rw [constantCoeff_map, hi]; exact (h m).2⟩

lemma isAutomorphism_map (hi : ∀ x, ‖i x‖ = ‖x‖) {τ : Fin j → series j P} (h : IsAutomorphism τ) :
    IsAutomorphism fun m => map i (τ m) :=
  ⟨fun m => ⟨isIntegral_map i hi (h.1 m).1, by rw [constantCoeff_map, hi]; exact (h.1 m).2⟩, by
    rw [← map_jacobian, constantCoeff_map, hi]; exact h.2⟩

lemma continuous_of_iso (hi : ∀ x, ‖i x‖ = ‖x‖) : Continuous i :=
  AddMonoidHomClass.continuous_of_bound i 1 fun x => by rw [hi, one_mul]

variable [IsUltrametricDist P] [CompleteSpace P]

lemma map_comp (hi : ∀ x, ‖i x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : series j P} (hf : IsBounded f) :
    map i (comparison τ f) = comparison (fun m => map i (τ m)) (map i f) := by
  ext J
  rw [coeff_map, coeff_comp, coeff_comp,
    (summable_comp hτ hρ0 hρ1 hf J).map_tsum i (continuous_of_iso i hi)]
  congr 1
  ext I
  rw [map_mul, ← coeff_map, ← coeff_map, map_monomials]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma evalAt_zero (f : series j P) : evalAt (fun _ => (0 : P)) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0]
  · rw [monomial_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun _ => (0 : P)) I = 0 := by
      unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (zero_pow hm)
    rw [this, mul_zero]

lemma constantCoeff_comp {ρ : ℝ} {τ : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← evalAt_zero, evalAt_comp hτ hρ0 hρ1 (fun _ => by simpa using hρ0) hf]
  simp only [evalAt_zero]

lemma norm_evalAt_const {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) {a : Fin j → P} (ha : IsInDomain a) :
    ‖evalAt a f‖ = ‖constantCoeff f‖ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hb : IsBounded f := ⟨_, hf.2⟩
  have hc0 : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have hfil : filtration ρ ‖constantCoeff f‖ 1 (f - C (constantCoeff f)) := by
    intro J
    rw [map_sub, coeff_C]
    by_cases hJ : J = 0
    · subst hJ
      simp [coeff_zero_eq_constantCoeff_apply]
      positivity
    · rw [if_neg hJ, sub_zero]
      have : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [this, pow_zero, mul_one]
      exact hf.2 J
  have h1 := norm_evalAt_of_mem_filtration hρ0 hρ1.le hρ (norm_nonneg _) hfil
  rw [eval_sub ha hb (hasBoundedCoeffs_C _), eval_C, pow_one] at h1
  have hlt : ‖evalAt a f - constantCoeff f‖ < ‖constantCoeff f‖ :=
    lt_of_le_of_lt h1 (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := evalAt a f - constantCoeff f)
    (y := constantCoeff f) hlt.ne
  rw [sub_add_cancel] at this
  rw [this, max_eq_right hlt.le]

theorem jacobian_comp_isBounded {ρ : ℝ} {τ : Fin j → series j P} {σ' : Fin j → series j P} (hτ : IsAdmissible ρ τ)
    (hσ : ∀ a, IsBounded (σ' a)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    jacobian (fun a => comparison τ (σ' a)) = comparison τ (jacobian σ') * jacobian τ := by
  have hent : (Matrix.of fun a b => pairing b (comparison τ (σ' a))) =
      (Matrix.of fun a c => comparison τ (pairing c (σ' a))) * Matrix.of fun c b => pairing b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, pderiv_comp hτ hρ0 hρ1 (hσ a)]
    rfl
  unfold jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (bounded (Fin j) P) :=
    Matrix.of fun a c => ⟨pairing c (σ' a), isBounded_pderiv (hσ a) c⟩
  have h1 : (Matrix.of fun a c => pairing c (σ' a)).det = (bounded (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h1]
  show _ = comparisonHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]
  rfl

lemma isBounded_jacobian {σ' : Fin j → series j P} (hσ : ∀ a, IsBounded (σ' a)) : IsBounded (jacobian σ') := by
  unfold jacobian
  rw [Matrix.det_apply]
  exact hasBoundedCoeffs_sum _ _ fun s _ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> rw [h]
    · rw [one_smul]
      exact hasBoundedCoeffs_prod _ _ fun a _ => isBounded_pderiv (hσ _) _
    · rw [Units.neg_smul, one_smul]
      exact hasBoundedCoeffs_neg (hasBoundedCoeffs_prod _ _ fun a _ => isBounded_pderiv (hσ _) _)

lemma supNorm_const {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) : supNorm f = ‖constantCoeff f‖ :=
  le_antisymm (supNorm_le (norm_nonneg _) hf.2) (by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact norm_coeff_le_supNorm ⟨_, hf.2⟩ 0)

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility
