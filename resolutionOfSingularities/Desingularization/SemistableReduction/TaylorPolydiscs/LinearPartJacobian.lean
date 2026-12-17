import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointWitnessDefs
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

section
variable {j : ℕ} {E : Type u} [NormedField E]

noncomputable def linearPartMatrix (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Matrix (Fin j) (Fin j) E :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (f a)

lemma jacobianAtOrigin_eq_det (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : jacobianAtOrigin f = (linearPartMatrix f).det := rfl

lemma hasSubst_of_constantCoeff_eq_zero {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h0 : ∀ m, constantCoeff (τ m) = 0) : HasSubst τ :=
  hasSubst_of_constantCoeff_zero h0

lemma subst_subst {a b : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (ha : ∀ m, constantCoeff (a m) = 0)
    (hb : ∀ m, constantCoeff (b m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) :
    subst b (subst a f) = subst (fun m => subst b (a m)) f :=
  subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero ha) (hasSubst_of_constantCoeff_eq_zero hb) f

lemma subst_X (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : subst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)) f = f := by
  have := congr_fun (subst_self (σ := Fin j) (R := E)) f
  simpa using this

lemma constantCoeff_pd (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show ((((0 : Fin j →₀ ℕ) b + 1 : ℕ) : E) * coeff (0 + Finsupp.single b 1) f) = _
  simp

lemma constantCoeff_jac (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) = jacobianAtOrigin τ := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, constantCoeff_pd]

lemma norm_det_le_factorial_mul_pow (M : Matrix (Fin j) (Fin j) E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ a b, ‖M a b‖ ≤ C) :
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

lemma isInt_of_supN_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I).trans h

end

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma eq_zero_or_eq_single_of_degree_le_one {J : Fin j →₀ ℕ} (h : J.degree ≤ 1) : J = 0 ∨ ∃ b, J = Finsupp.single b 1 := by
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

variable {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E}

lemma coeff_subst_eq_tsum (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (J : Fin j →₀ ℕ) : coeff J (subst τ f) = ∑' I, coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]

lemma monoS_single (m : Fin j) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single m 1) = τ m := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst; rw [Finsupp.prod_single_index (by simp), pow_one]

lemma constantCoeff_subst_of_constantCoeff_eq_zero (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) :
    constantCoeff (subst τ f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_tsum h0, tsum_eq_single 0]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_zero_one, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    have : 0 < I.degree := Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I 0 (by simpa using this), mul_zero]

lemma coeff_single_subst (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (m : Fin j) :
    coeff (Finsupp.single m 1) (subst τ f) =
      ∑ b, coeff (Finsupp.single b 1) f * coeff (Finsupp.single m 1) (τ b) := by
  classical
  rw [coeff_subst_eq_tsum h0, tsum_eq_sum (s := insert 0 (Finset.univ.image fun b => Finsupp.single b 1))]
  · rw [Finset.sum_insert, Finset.sum_image]
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_one, if_neg (by simp), mul_zero, zero_add]
      exact Finset.sum_congr rfl fun b _ => by rw [monoS_single]
    · intro a _ b _ hab; exact Finsupp.single_left_injective one_ne_zero hab
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro b hb; exact Finsupp.single_ne_zero.2 one_ne_zero hb
  · intro I hI
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hI
    have : 1 < I.degree := by
      by_contra hc
      rcases eq_zero_or_eq_single_of_degree_le_one (not_lt.1 hc) with h | ⟨b, hb⟩
      · exact hI.1 h
      · exact hI.2 b hb.symm
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I _ (by simpa using this), mul_zero]

lemma linearPartMatrix_subst (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) :
    linearPartMatrix (fun a => subst τ (f a)) = linearPartMatrix f * linearPartMatrix τ := by
  ext a m
  simp only [linearPartMatrix, Matrix.of_apply, Matrix.mul_apply]
  exact coeff_single_subst h0 (f a) m

lemma jacobianAtOrigin_subst (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) :
    jacobianAtOrigin (fun a => subst τ (f a)) = jacobianAtOrigin f * jacobianAtOrigin τ := by
  rw [jacobianAtOrigin_eq_det, jacobianAtOrigin_eq_det, jacobianAtOrigin_eq_det, linearPartMatrix_subst h0, Matrix.det_mul]

lemma coeff_subst_eq_of_coeff_eq_of_degree_le (h0 : ∀ m, constantCoeff (τ m) = 0) {f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} {J : Fin j →₀ ℕ}
    (h : ∀ I : Fin j →₀ ℕ, I.degree ≤ J.degree → coeff I f = coeff I f') :
    coeff J (subst τ f) = coeff J (subst τ f') := by
  rw [coeff_subst_eq_tsum h0, coeff_subst_eq_tsum h0]
  congr 1; ext I
  by_cases hI : I.degree ≤ J.degree
  · rw [h I hI]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I J (by omega), mul_zero, mul_zero]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect
