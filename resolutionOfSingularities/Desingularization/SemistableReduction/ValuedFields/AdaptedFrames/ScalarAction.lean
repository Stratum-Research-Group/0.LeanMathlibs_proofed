import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Displacement
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

noncomputable def scalar (lam : P) (g : series j P) : series j P := fun I => coeff I g * lam ^ I.degree

lemma coeff_smul (lam : P) (g : series j P) (I : Fin j →₀ ℕ) : coeff I (scalar lam g) = coeff I g * lam ^ I.degree := rfl

lemma evalAt_smul (lam : P) (g : series j P) (a : Fin j → P) :
    evalAt a (scalar lam g) = evalAt (fun m => lam * a m) g := by
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum]
  congr 1
  funext I
  rw [coeff_smul, monomial_smul]
  ring

lemma partialDeriv_smul (lam : P) (g : series j P) (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (scalar lam g) = C lam * scalar lam (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m g) := by
  ext K
  rw [SeriesComposition.coeff_pderiv, coeff_smul, coeff_C_mul, coeff_smul, SeriesComposition.coeff_pderiv, map_add,
    Finsupp.degree_single, pow_succ]
  ring

lemma evalAt_C_mul (a : Fin j → P) (c : P) (g : series j P) : evalAt a (C c * g) = c * evalAt a g := by
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum, ← tsum_mul_left]
  congr 1
  funext I
  rw [coeff_C_mul]
  ring

lemma partialDeriv_sub_C (m : Fin j) (g : series j P) (c : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (g - C c) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m g := by
  ext K
  rw [SeriesComposition.coeff_pderiv, SeriesComposition.coeff_pderiv, map_sub, coeff_C, if_neg, sub_zero]
  intro h
  have := congrArg (fun F => F m) h
  simp at this

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto

omit honto [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))] in
lemma evalAt_jacobian_det {β : Fin j → series j P} (hβb : ∀ m, IsBounded (β m)) {y : Fin j → P} (hy : IsInDomain y) :
    (Matrix.of fun i m => evalAt y (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (β i))).det = evalAt y (jacobian β) := by
  let M : Matrix (Fin j) (Fin j) (SeriesComposition.bounded (Fin j) P) :=
    Matrix.of fun i m => ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (β i), SeriesComposition.isBounded_pderiv (hβb i) m⟩
  have e3 : (((SeriesComposition.bounded (Fin j) P).val : SeriesComposition.bounded (Fin j) P →+* series j P) M.det) = jacobian β := by
    rw [RingHom.map_det]; rfl
  have e4 : ((SeriesComposition.evalHom y hy : SeriesComposition.bounded (Fin j) P →+* P) M.det) =
      (Matrix.of fun i m => evalAt y (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (β i))).det := by
    rw [RingHom.map_det]; rfl
  rw [← e4, ← e3]; rfl

theorem finite_decks (hFZ : FiniteZeros.{u}) (hA : analyticFrame S hj) (hE : ExistsDeckTransformation S hj) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)))
    {ρ : ℝ} (hρ : ρ < 1) : {δ | IsDeckTransformation S hj δ ∧ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ ≤ ρ}.Finite := by
  set β := beta S hj with hβdef
  have hβb : ∀ m, IsBounded (β m) := fun m => hasBoundedCoeffs_comparisonMap m
  set r := max ρ (1 / 2) with hrdef
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt hρ (by norm_num)
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; linarith
  set f : Fin j → series j P := fun i => scalar lam (β i - C (evalAt 0 (β i))) with hf
  have hbd : ∀ i, IsBounded (β i - C (evalAt 0 (β i))) := fun i => SeriesComposition.hasBoundedCoeffs_sub (hβb i) (SeriesComposition.hasBoundedCoeffs_C _)
  have hrestr : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i) := by
    intro i ε hε
    set M := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (β i - C (evalAt 0 (β i)))
    have hM := SeriesComposition.supNorm_nonneg (β i - C (evalAt 0 (β i)))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < M + 1)) hr1
    apply (SeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset
    intro I hI
    simp only [Set.mem_setOf_eq] at hI ⊢
    by_contra hdeg; push_neg at hdeg
    have h1 : ‖coeff I (f i)‖ ≤ M * r ^ I.degree := by
      rw [hf, coeff_smul, norm_mul, norm_pow, hlam]
      exact mul_le_mul_of_nonneg_right (SeriesComposition.norm_coeff_le_supNorm (hbd i) I) (pow_nonneg hr0.le _)
    have h2 : M * r ^ I.degree ≤ (M + 1) * r ^ N :=
      mul_le_mul (by linarith) (pow_le_pow_of_le_one hr0.le hr1.le hdeg.le) (pow_nonneg hr0.le _) (by linarith)
    have h3 : (M + 1) * r ^ N < ε := by
      have := mul_lt_mul_of_pos_left hN (by linarith : (0:ℝ) < M + 1)
      rwa [mul_div_cancel₀ _ (by linarith : (M + 1) ≠ 0)] at this
    linarith
  have hc : 0 < r ^ j * ‖constantCoeff (jacobian β)‖ := mul_pos (pow_pos hr0 _) (norm_pos_iff.2 hJ.1)
  have hjac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → r ^ j * ‖constantCoeff (jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun i m => evalAt a (MvPowerSeries.map (algebraMap P P) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (f i))))‖ := by
    intro a ha
    have hy : IsInDomain fun m => lam * a m := fun m => by
      rw [norm_mul, hlam]; exact (mul_le_of_le_one_right hr0.le (ha m)).trans_lt hr1
    have e : (Matrix.of fun i m => evalAt a (MvPowerSeries.map (algebraMap P P) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (f i)))) =
        lam • Matrix.of fun i m => evalAt (fun m => lam * a m) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Algebra.algebraMap_self, MvPowerSeries.map_id,
        RingHom.id_apply, hf, partialDeriv_smul, evalAt_C_mul, evalAt_smul, partialDeriv_sub_C]
    rw [e, Matrix.det_smul, evalAt_jacobian_det hβb hy, norm_mul, norm_pow, hlam, Fintype.card_fin,
      norm_eval_constantNorm hJ hy]
  have hZ := (hFZ P P j f _ hc hrestr hjac).1
  set F : (Fin j → series j P) → Fin j → P := fun δ m => evalAt 0 (δ m) / lam with hF
  refine Set.Finite.of_finite_image (f := F) (hZ.subset ?_) ?_
  · rintro _ ⟨δ, ⟨hδ, hδρ⟩, rfl⟩
    refine ⟨fun m => ?_, fun i => ?_⟩
    · rw [hF]; simp only
      rw [norm_div, hlam, div_le_one hr0, eval_zero_point]
      exact (norm_const_le_displacement hδ.1 m).trans (hδρ.trans (le_max_left _ _))
    · simp only [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply, hf, evalAt_smul]
      have e : (fun m => lam * F δ m) = fun m => evalAt 0 (δ m) := funext fun m => by
        rw [hF]; simp only; field_simp
      rw [e]
      have h0D : IsInDomain (0 : Fin j → P) := fun m => by simp
      have hyD : IsInDomain fun m => evalAt 0 (δ m) := mem_domain_eval hδ.1 h0D
      rw [SeriesComposition.eval_sub hyD (hβb i) (SeriesComposition.hasBoundedCoeffs_C _), SeriesComposition.eval_C,
        ← eval_comp hδ.1 h0D (hβb i), hδ.2.1 i, sub_self]
  · intro δ hδ δ' hδ' he
    have h0D : IsInDomain (0 : Fin j → P) := fun m => by simp
    refine automorphism_unique hβb hJ hδ.1.1 hδ'.1.1 (fun m => by rw [hδ.1.2.1, hδ'.1.2.1]) h0D (fun m => ?_)
    have := congr_fun he m
    simp only [hF] at this
    exact (div_left_inj' hlam0).1 this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
