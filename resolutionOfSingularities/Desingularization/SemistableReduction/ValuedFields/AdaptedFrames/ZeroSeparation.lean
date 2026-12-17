import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ScalarAction
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

theorem zero_separated (hFZ : FiniteZeros.{u}) {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
    (hontoP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (E : Subfield P) (hE : IsClosed (E : Set P)) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r)
    {j : ℕ} (β : Fin j → series j P) (hβb : ∀ m, IsBounded (β m)) (hmem : ∀ m I, coeff I (β m) ∈ E)
    (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) {a' : Fin j → P} (ha' : IsInDomain a')
    (hβa : ∀ m, evalAt a' (β m) = evalAt 0 (β m)) : ∀ m, IsSeparable E (a' m) := by
  intro m0
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := SeriesComposition.exists_radius ha'
  set r := max ρ (1 / 2) with hrdef
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt hρ1 (by norm_num)
  obtain ⟨lam, hlamE, hlam⟩ := honto r hr0.le
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; linarith
  set f : Fin j → series j P := fun i => Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.scalar lam (β i - C (evalAt 0 (β i))) with hf
  have hbd : ∀ i, IsBounded (β i - C (evalAt 0 (β i))) :=
    fun i => SeriesComposition.hasBoundedCoeffs_sub (hβb i) (SeriesComposition.hasBoundedCoeffs_C _)
  have hfE : ∀ i I, coeff I (f i) ∈ E := by
    intro i I
    rw [hf]; simp only; rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.coeff_smul, map_sub, coeff_C]
    refine E.mul_mem (E.sub_mem (hmem i I) ?_) (E.pow_mem hlamE _)
    split_ifs with h
    · rw [DeckTransformationExistence.eval_zero_point, ← coeff_zero_eq_constantCoeff_apply]; exact hmem i 0
    · exact E.zero_mem
  have hrestrP : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i) := by
    intro i ε hε
    set M := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (β i - C (evalAt 0 (β i)))
    have hM := SeriesComposition.supNorm_nonneg (β i - C (evalAt 0 (β i)))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < M + 1)) hr1
    apply (SeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI ⊢
    by_contra hdeg; push Not at hdeg
    have h1 : ‖coeff I (f i)‖ ≤ M * r ^ I.degree := by
      rw [hf, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.coeff_smul, norm_mul, norm_pow, hlam]
      exact mul_le_mul_of_nonneg_right (SeriesComposition.norm_coeff_le_supNorm (hbd i) I) (pow_nonneg hr0.le _)
    have h2 : M * r ^ I.degree ≤ (M + 1) * r ^ N :=
      mul_le_mul (by linarith) (pow_le_pow_of_le_one hr0.le hr1.le hdeg.le)
        (pow_nonneg hr0.le _) (by linarith)
    have h3 : (M + 1) * r ^ N < ε := by
      have := mul_lt_mul_of_pos_left hN (by linarith : (0:ℝ) < M + 1)
      rwa [mul_div_cancel₀ _ (by linarith : (M + 1) ≠ 0)] at this
    linarith
  have : CompleteSpace E := @IsClosed.completeSpace_coe P _ _ (E : Set P) hE
  let inst : NormedAlgebra E P :=
    { (inferInstance : Algebra E P) with
      norm_smul_le := fun c x => by rw [Algebra.smul_def]; exact (norm_mul _ _).le }
  let fE : Fin j → MvPowerSeries (Fin j) E := fun i I => ⟨coeff I (f i), hfE i I⟩
  have hmap : ∀ i, MvPowerSeries.map (algebraMap E P) (fE i) = f i := by
    intro i; ext I; rw [coeff_map]; rfl
  have hmapd : ∀ i m, MvPowerSeries.map (algebraMap E P) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (fE i)) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (f i) := by
    intro i m; ext K
    rw [coeff_map, SeriesComposition.coeff_pderiv, SeriesComposition.coeff_pderiv, map_mul, map_natCast]; rfl
  have hrestr : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (fE i) := fun i ε hε => hrestrP i ε hε
  have hc : 0 < r ^ j * ‖constantCoeff (jacobian β)‖ :=
    mul_pos (pow_pos hr0 _) (norm_pos_iff.2 hJ.1)
  have hjac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → r ^ j * ‖constantCoeff (jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun i m =>
        evalAt a (MvPowerSeries.map (algebraMap E P) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (fE i))))‖ := by
    intro a ha
    have hy : IsInDomain fun m => lam * a m := fun m => by
      rw [norm_mul, hlam]; exact (mul_le_of_le_one_right hr0.le (ha m)).trans_lt hr1
    have e : (Matrix.of fun i m => evalAt a (MvPowerSeries.map (algebraMap E P) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (fE i)))) =
        lam • Matrix.of fun i m => evalAt (fun m => lam * a m) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hmapd, hf, partialDeriv_smul, evalAt_C_mul,
        evalAt_smul, partialDeriv_sub_C]
    rw [e, Matrix.det_smul, evalAt_jacobian_det hβb hy, norm_mul, norm_pow, hlam, Fintype.card_fin,
      norm_eval_constantNorm hJ hy]
  set a : Fin j → P := fun m => a' m / lam with hadef
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := fun m => by
    rw [hadef]; simp only
    rw [norm_div, hlam, div_le_one hr0]; exact (hρ m).trans (le_max_left _ _)
  have hlama : (fun m => lam * a m) = a' := funext fun m => by
    rw [hadef]; simp only; field_simp
  have hzero : ∀ i, evalAt a (MvPowerSeries.map (algebraMap E P) (fE i)) = 0 := by
    intro i
    rw [hmap, hf]; simp only
    rw [evalAt_smul, hlama, SeriesComposition.eval_sub ha' (hβb i) (SeriesComposition.hasBoundedCoeffs_C _), SeriesComposition.eval_C,
      hβa i, sub_self]
  have hsep : IsSeparable E (a m0) := (hFZ E P j fE _ hc hrestr hjac).2 a ha1 hzero m0
  have e0 : a' m0 = a m0 * algebraMap E P ⟨lam, hlamE⟩ := by
    rw [hadef]; show a' m0 = a' m0 / lam * lam; rw [div_mul_cancel₀ _ hlam0]
  rw [e0]
  exact Field.isSeparable_mul hsep (isSeparable_algebraMap _)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
