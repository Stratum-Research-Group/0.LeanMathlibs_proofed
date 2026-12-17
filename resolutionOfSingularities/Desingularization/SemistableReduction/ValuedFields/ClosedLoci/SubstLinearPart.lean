import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussPointFiniteness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect

section
variable {j : ℕ} {E : Type u} [NormedField E]

noncomputable def linearMap (f : Fin j → series j E) : Matrix (Fin j) (Fin j) E :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (f a)

lemma linearPart_eq (f : Fin j → series j E) : linearPart f = (linearMap f).det := rfl

lemma constantCoeff_eq_zero {τ : Fin j → series j E} (h0 : ∀ m, constantCoeff (τ m) = 0) : HasSubst τ :=
  hasSubst_of_constantCoeff_zero h0

lemma subst_subst {a b : Fin j → series j E} (ha : ∀ m, constantCoeff (a m) = 0)
    (hb : ∀ m, constantCoeff (b m) = 0) (f : series j E) :
    subst b (subst a f) = subst (fun m => subst b (a m)) f :=
  subst_comp_subst_apply (constantCoeff_eq_zero ha) (constantCoeff_eq_zero hb) f

lemma subst_X_self (f : series j E) : subst (fun m => (X m : series j E)) f = f := by
  have h := congr_fun (subst_self (σ := Fin j) (R := E)) f
  simpa using h

lemma constantCoeff_pderiv (b : Fin j) (f : series j E) :
    constantCoeff (pairing b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show ((((0 : Fin j →₀ ℕ) b + 1 : ℕ) : E) * coeff (0 + Finsupp.single b 1) f) = _
  simp

lemma constantCoeff_jacobian (τ : Fin j → series j E) : constantCoeff (jacobian τ) = linearPart τ := by
  unfold jacobian linearPart
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, constantCoeff_pderiv]

lemma norm_det_le (M : Matrix (Fin j) (Fin j) E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ a b, ‖M a b‖ ≤ C) :
    ‖M.det‖ ≤ (Nat.factorial j : ℝ) * C ^ j := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ s : Equiv.Perm (Fin j), ‖Equiv.Perm.sign s • ∏ i, M (s i) i‖ ≤ C ^ j := by
    intro s
    have h2 : ‖∏ i, M (s i) i‖ ≤ C ^ j := by
      rw [norm_prod]
      calc ∏ i, ‖M (s i) i‖ ≤ ∏ _i : Fin j, C :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)
        _ = C ^ j := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h1 | h1
    · rw [h1, one_smul]; exact h2
    · rw [h1, Units.neg_smul, one_smul, norm_neg]; exact h2
  calc ∑ s : Equiv.Perm (Fin j), ‖Equiv.Perm.sign s • ∏ i, M (s i) i‖
      ≤ ∑ _s : Equiv.Perm (Fin j), C ^ j := Finset.sum_le_sum fun s _ => key s
    _ = _ := by simp [Fintype.card_perm]

lemma isIntegral_of_supNorm_le {f : series j E} (hf : IsBounded f) (h : supNorm f ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f :=
  fun I => (norm_coeff_le_supNorm hf I).trans h

end

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma degree_le_one {J : Fin j →₀ ℕ} (h : J.degree ≤ 1) : J = 0 ∨ ∃ b, J = Finsupp.single b 1 := by
  classical
  by_cases h0 : J = 0
  · exact Or.inl h0
  right
  obtain ⟨b, hb⟩ : ∃ b, J b ≠ 0 := by
    by_contra! hc; exact h0 (Finsupp.ext hc)
  rw [Finsupp.degree_eq_sum] at h
  have hsum : ∑ i, J i = J b + ∑ i ∈ Finset.univ.erase b, J i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
  have hb1 : J b = 1 := by omega
  have hrest : ∑ i ∈ Finset.univ.erase b, J i = 0 := by omega
  refine ⟨b, Finsupp.ext fun c => ?_⟩
  by_cases hc : c = b
  · subst hc; simp [hb1]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hc)]
    exact (Finset.sum_eq_zero_iff.1 hrest) c (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)

variable {τ : Fin j → series j E}

lemma coeff_subst_eq_tsum (h0 : ∀ m, constantCoeff (τ m) = 0) (f : series j E)
    (J : Fin j →₀ ℕ) : coeff J (subst τ f) = ∑' I, coeff I f * coeff J (monomialSet τ I) := by
  rw [← comp_eq_subst h0, coeff_comp]

lemma monomial_subst_single (m : Fin j) : monomialSet τ (Finsupp.single m 1) = τ m := by
  unfold monomialSet; rw [Finsupp.prod_single_index (by simp), pow_one]

lemma constantCoeff_subst (h0 : ∀ m, constantCoeff (τ m) = 0) (f : series j E) :
    constantCoeff (subst τ f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_tsum h0, tsum_eq_single 0]
  · rw [monomialSum_zero, coeff_zero_one, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    have hpos : 0 < I.degree := Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    rw [support_monomial h0 I 0 (by simpa using hpos), mul_zero]

lemma linearPart_subst (h0 : ∀ m, constantCoeff (τ m) = 0) (f : series j E) (m : Fin j) :
    coeff (Finsupp.single m 1) (subst τ f) =
      ∑ b, coeff (Finsupp.single b 1) f * coeff (Finsupp.single m 1) (τ b) := by
  classical
  rw [coeff_subst_eq_tsum h0, tsum_eq_sum (s := insert 0 (Finset.univ.image fun b => Finsupp.single b 1))]
  · rw [Finset.sum_insert, Finset.sum_image]
    · rw [monomialSum_zero, coeff_one, if_neg (by simp), mul_zero, zero_add]
      exact Finset.sum_congr rfl fun b _ => by rw [monomial_subst_single]
    · intro a _ b _ hab; exact Finsupp.single_left_injective one_ne_zero hab
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro b hb; exact Finsupp.single_ne_zero.2 one_ne_zero hb
  · intro I hI
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hI
    have h1 : 1 < I.degree := by
      by_contra hc
      rcases degree_le_one (not_lt.1 hc) with h | ⟨b, hb⟩
      · exact hI.1 h
      · exact hI.2 b hb.symm
    rw [support_monomial h0 I _ (by simpa using h1), mul_zero]

lemma linearMatrix_subst (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Fin j → series j E) :
    linearMap (fun a => subst τ (f a)) = linearMap f * linearMap τ := by
  ext a m
  simp only [linearMap, Matrix.of_apply, Matrix.mul_apply]
  exact linearPart_subst h0 (f a) m

lemma linearPart_subst_comp (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Fin j → series j E) :
    linearPart (fun a => subst τ (f a)) = linearPart f * linearPart τ := by
  rw [linearPart_eq, linearPart_eq, linearPart_eq, linearMatrix_subst h0, Matrix.det_mul]

lemma coeff_subst_congr (h0 : ∀ m, constantCoeff (τ m) = 0) {f f' : series j E} {J : Fin j →₀ ℕ}
    (h : ∀ I : Fin j →₀ ℕ, I.degree ≤ J.degree → coeff I f = coeff I f') :
    coeff J (subst τ f) = coeff J (subst τ f') := by
  rw [coeff_subst_eq_tsum h0, coeff_subst_eq_tsum h0]
  congr 1; ext I
  by_cases hI : I.degree ≤ J.degree
  · rw [h I hI]
  · rw [support_monomial h0 I J (by omega), mul_zero, mul_zero]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect
