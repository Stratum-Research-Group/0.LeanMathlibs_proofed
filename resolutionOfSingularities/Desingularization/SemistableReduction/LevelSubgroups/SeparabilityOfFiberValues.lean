import Desingularization.SemistableReduction.LevelSubgroups.FinitenessOfBoundedDecks
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

theorem isSeparable_of_evalAt_eq_evalAt_zero (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
    (hontoP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (E : Subfield P) (hE : IsClosed (E : Set P)) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r)
    {j : ℕ} (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hmem : ∀ m I, coeff I (β m) ∈ E)
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {a' : Fin j → P} (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (hβa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β m)) : ∀ m, IsSeparable E (a' m) := by
  intro m0
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha'
  set r := max ρ (1 / 2) with hrdef
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt hρ1 (by norm_num)
  obtain ⟨lam, hlamE, hlam⟩ := honto r hr0.le
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlam
    linarith
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.rescale lam (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i))) with hf
  have hbd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i))) :=
    fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hβb i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hfE : ∀ i I, coeff I (f i) ∈ E := by
    intro i I
    rw [hf]
    simp only
    rw [Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.coeff_rescale, map_sub, coeff_C]
    refine E.mul_mem (E.sub_mem (hmem i I) ?_) (E.pow_mem hlamE _)
    split_ifs with h
    · rw [PointwiseOrthonormalFrame.eval_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
      exact hmem i 0
    · exact E.zero_mem
  have hrestrP : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i) := by
    intro i ε hε
    set M := Desingularization.NonarchimedeanAnalysis.supNorm (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i)))
    have hM := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i)))
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < M + 1)) hr1
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI ⊢
    by_contra hdeg
    push Not at hdeg
    have h1 : ‖coeff I (f i)‖ ≤ M * r ^ I.degree := by
      rw [hf, Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.coeff_rescale, norm_mul, norm_pow, hlam]
      exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbd i) I) (pow_nonneg hr0.le _)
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
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def]
        exact (norm_mul _ _).le }
  let fE : Fin j → MvPowerSeries (Fin j) E := fun i I => ⟨coeff I (f i), hfE i I⟩
  have hmap : ∀ i, MvPowerSeries.map (algebraMap E P) (fE i) = f i := by
    intro i
    ext I
    rw [coeff_map]
    rfl
  have hmapd : ∀ i m, MvPowerSeries.map (algebraMap E P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (fE i)) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i) := by
    intro i m
    ext K
    rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_mul, map_natCast]
    rfl
  have hrestr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fE i) := fun i ε hε => hrestrP i ε hε
  have hc : 0 < r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ :=
    mul_pos (pow_pos hr0 _) (norm_pos_iff.2 hJ.1)
  have hjac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun i m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap E P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (fE i))))‖ := by
    intro a ha
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => lam * a m := fun m => by
      rw [norm_mul, hlam]
      exact (mul_le_of_le_one_right hr0.le (ha m)).trans_lt hr1
    have e : (Matrix.of fun i m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap E P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (fE i)))) =
        lam • Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => lam * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hmapd, hf, pderiv_rescale,
        evalAt_C_mul, evalAt_rescale, pderiv_sub_C]
    rw [e, Matrix.det_smul, det_evalAt_pderiv_eq_evalAt_jacobian hβb hy, norm_mul, norm_pow, hlam, Fintype.card_fin,
      norm_eval_eq_norm_constantCoeff hJ hy]
  set a : Fin j → P := fun m => a' m / lam with hadef
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := fun m => by
    rw [hadef]
    simp only
    rw [norm_div, hlam, div_le_one hr0]
    exact (hρ m).trans (le_max_left _ _)
  have hlama : (fun m => lam * a m) = a' := funext fun m => by
    rw [hadef]
    simp only
    field_simp
  have hzero : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap E P) (fE i)) = 0 := by
    intro i
    rw [hmap, hf]
    simp only
    rw [evalAt_rescale, hlama, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha' (hβb i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
      hβa i, sub_self]
  have hsep : IsSeparable E (a m0) := (hFZ E P j fE _ hc hrestr hjac).2 a ha1 hzero m0
  have e0 : a' m0 = a m0 * algebraMap E P ⟨lam, hlamE⟩ := by
    rw [hadef]
    show a' m0 = a' m0 / lam * lam
    rw [div_mul_cancel₀ _ hlam0]
  rw [e0]
  exact Field.isSeparable_mul hsep (isSeparable_algebraMap _)

end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
