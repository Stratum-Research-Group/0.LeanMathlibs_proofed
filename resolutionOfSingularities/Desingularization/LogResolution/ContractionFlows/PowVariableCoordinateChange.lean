import Desingularization.LogResolution.ContractionFlows.PthRootCoeffSeries
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [CommRing P]

noncomputable def substPowVariable (i : σ) (p : ℕ) : σ → MvPowerSeries σ P := fun m => if m = i then X m ^ p else X m

lemma constantCoeff_substPowVariable {i : σ} {p : ℕ} (hp : p ≠ 0) : ∀ m, constantCoeff (substPowVariable (P := P) i p m) = 0 := by
  intro m
  unfold substPowVariable
  split_ifs <;> simp [hp]

lemma prod_X_pow_eq_monomial (S : Finset σ) (E : σ → ℕ) :
    ∏ s ∈ S, (X s : MvPowerSeries σ P) ^ E s = monomial (∑ s ∈ S, Finsupp.single s (E s)) 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, X_pow_eq, monomial_mul_monomial, mul_one]

lemma coeff_single_one_subst_substPowVariable {i : σ} {p : ℕ} (hp : 2 ≤ p) (H : MvPowerSeries σ P) :
    coeff (Finsupp.single i 1) (subst (substPowVariable (P := P) i p) H) = 0 := by
  have hs : HasSubst (substPowVariable (P := P) i p) := hasSubst_of_constantCoeff_zero (constantCoeff_substPowVariable (by omega))
  rw [coeff_subst hs]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  have e : (d.prod fun s e => substPowVariable (P := P) i p s ^ e) =
      ∏ s, (X s : MvPowerSeries σ P) ^ (if s = i then p * d s else d s) := by
    rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _)]
    apply Finset.prod_congr rfl
    intro s _
    unfold substPowVariable
    split_ifs <;> simp [pow_mul]
  rw [e, prod_X_pow_eq_monomial, coeff_monomial, if_neg, smul_zero]
  intro h
  have := congrArg (fun K : σ →₀ ℕ => K i) h
  simp only [Finsupp.single_eq_same, Finsupp.finsetSum_apply, Finsupp.single_apply] at this
  rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (by simp), if_pos rfl, if_pos rfl] at this
  rcases Nat.eq_zero_or_pos (d i) with h0 | h0
  · rw [h0] at this
    simp at this
  · nlinarith

lemma det_linearCoeff_updateVariable (i : σ) (y : MvPowerSeries σ P) (hy : coeff (Finsupp.single i 1) y = 1) :
    Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (updateVariable i y l)) = 1 := by
  have hM : (Matrix.of fun l m => coeff (Finsupp.single m 1) (updateVariable i y l)) =
      (1 : Matrix σ σ P).updateRow i
        (∑ k, (fun m => coeff (Finsupp.single m 1) y) k • (1 : Matrix σ σ P) k) := by
    ext l m
    by_cases hl : l = i
    · subst hl
      rw [Matrix.updateRow_self]
      simp [updateVariable, Matrix.one_apply]
    · rw [Matrix.updateRow_ne hl]
      simp only [Matrix.of_apply, updateVariable, if_neg hl, coeff_X, Matrix.one_apply]
      by_cases hlm : l = m
      · subst hlm
        simp
      · rw [if_neg hlm, if_neg]
        intro h
        exact hlm ((Finsupp.single_left_inj one_ne_zero).1 h).symm
  rw [hM, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
  exact hy

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {p : ℕ} [Fact p.Prime] [CharP P p]

theorem exists_coordinate_change_pow_eq_subst (rt : P → P) (hrt : ∀ x, rt x ^ p = x)
    (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1)
    (f : MvPowerSeries σ P) (i : σ) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hκ : coeff (Finsupp.single i 1) f ≠ 0)
    (hpd : ∀ m I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖) :
    ∃ (c : σ → MvPowerSeries σ P) (g : MvPowerSeries σ P),
      (∀ m, AlgClosedValuedFields.CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (c l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧
      g ^ p = subst (fun m => if m = i then (X m : MvPowerSeries σ P) ^ p else X m) (subst c f) ∧
      coeff (Finsupp.single i 1) g ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : p ≠ 0 := by omega
  obtain ⟨B, hB⟩ := hf
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = coeff (Finsupp.single i 1) f := ⟨_, rfl⟩
  have hu0 := constantCoeff_remainderDivSeries_sub_X hrt f i
  have hu := two_le_degree_of_coeff_remainderDivSeries_sub_X_ne_zero (rt := rt) f i hκ
  have hu1 := norm_coeff_remainderDivSeries_sub_X_le_one hrt f i hκ hpd hnat
  rw [← hκd] at hu0 hu hu1 hκ hpd
  obtain ⟨u, hud⟩ : ∃ u, u = remainderDivSeries p rt f κ - X i := ⟨_, rfl⟩
  rw [← hud] at hu0 hu hu1
  obtain ⟨c, hcd⟩ : ∃ c, c = updateVariable i (substInverseLimit i u) := ⟨_, rfl⟩
  have hc0 : ∀ m, constantCoeff (c m) = 0 := hcd ▸ constantCoeff_updateVariable (constantCoeff_substInverseLimit hu0 hu)
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hc1 : ∀ m I, ‖coeff I (c m)‖ ≤ 1 := fun m => by
    rw [hcd]
    unfold updateVariable
    split_ifs
    · exact norm_coeff_substInverseLimit_le_one hu0 hu1
    · exact norm_coeff_X_le_one m
  have hφ0 := constantCoeff_substPowVariable (P := P) (i := i) hp0
  have hφs : HasSubst (substPowVariable (P := P) i p) := hasSubst_of_constantCoeff_zero hφ0
  have hφ1 : ∀ m I, ‖coeff I (substPowVariable (P := P) i p m)‖ ≤ 1 := fun m => by
    unfold substPowVariable
    split_ifs
    · exact norm_coeff_pow_le_one (norm_coeff_X_le_one m) p
    · exact norm_coeff_X_le_one m
  have hw : subst c (remainderDivSeries p rt f κ) = X i := by
    have := subst_updateVariable_substInverseLimit hu0 hu
    rwa [hud, add_sub_cancel, ← hud, ← hcd] at this
  have hcf : subst c f = C κ * X i + (subst c (pthRootCoeffSeries p rt f)) ^ p := by
    conv_lhs => rw [eq_C_mul_remainderDivSeries_add_pow (p := p) (rt := rt) f hκ]
    rw [subst_add hcs, subst_mul hcs, subst_pow hcs, subst_C, hw]
  have hch : CharP (MvPowerSeries σ P) p :=
    charP_of_injective_algebraMap (algebraMap P (MvPowerSeries σ P)).injective p
  refine ⟨c, C (rt κ) * X i + subst (substPowVariable i p) (subst c (pthRootCoeffSeries p rt f)),
    fun m => ⟨hc1 m, hc0 m⟩, ?_, ?_, ?_, ?_⟩
  · rw [hcd, det_linearCoeff_updateVariable i (substInverseLimit i u) (coeff_single_one_substInverseLimit hu0 hu), norm_one]
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := max 1 B) ?_)
    exact norm_coeff_subst_le hφ0 hφ1 (le_trans zero_le_one (le_max_left _ _))
      (norm_coeff_subst_le hc0 hc1 (le_trans zero_le_one (le_max_left _ _)) (norm_coeff_pthRootCoeffSeries_le hrt f hB))
  · change _ = subst (substPowVariable i p) (subst c f)
    rw [add_pow_char, mul_pow, ← map_pow, hrt, hcf, subst_add hφs, subst_mul hφs, subst_pow hφs,
      subst_C, subst_X hφs]
    simp [substPowVariable]
  · rw [map_add, coeff_single_one_subst_substPowVariable hp2, add_zero, coeff_C_mul, coeff_X, if_pos rfl, mul_one]
    intro h
    apply hκ
    rw [← hrt κ, h, zero_pow hp0]

end

end Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit
