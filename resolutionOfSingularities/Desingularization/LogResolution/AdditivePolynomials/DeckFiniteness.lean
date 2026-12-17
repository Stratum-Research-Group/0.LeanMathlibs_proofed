import Desingularization.LogResolution.AdditivePolynomials.DeckDisplacementBound
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

noncomputable def rescale (lam : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff I g * lam ^ I.degree

lemma coeff_rescale (lam : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (rescale lam g) = coeff I g * lam ^ I.degree := rfl

lemma evalTsum_rescale (lam : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j → P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (rescale lam g) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => lam * a m) g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1
  funext I
  rw [coeff_rescale, monomialEval_const_mul]
  ring

lemma formalPartialDeriv_rescale (lam : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescale lam g) = C lam * rescale lam (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g) := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_rescale, coeff_C_mul, coeff_rescale, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_add,
    Finsupp.degree_single, pow_succ]
  ring

lemma evalTsum_C_mul (a : Fin j → P) (c : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum a (C c * g) = c * Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_left]
  congr 1
  funext I
  rw [coeff_C_mul]
  ring

lemma formalPartialDeriv_sub_C (m : Fin j) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (c : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (g - C c) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_sub, coeff_C, if_neg, sub_zero]
  intro h
  have := congrArg (fun F => F m) h
  simp at this

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

omit honto [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] in
lemma det_formalPartialDeriv_eq_evalTsum_jacobian {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i))).det = Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
  let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun i m => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβb i) m⟩
  have e3 : (((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) M.det) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
    rw [RingHom.map_det]; rfl
  have e4 : ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom y hy : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* P) M.det) =
      (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i))).det := by
    rw [RingHom.map_det]; rfl
  rw [← e4, ← e3]; rfl

theorem finite_isDeckTransformation_of_displacement_le (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {ρ : ℝ} (hρ : ρ < 1) : {δ | IsDeckTransformation S hj δ ∧ displacement δ ≤ ρ}.Finite := by
  set β := baseMap S hj with hβdef
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => hasBoundedCoeffs_baseMap m
  set r := max ρ (1 / 2) with hrdef
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt hρ (by norm_num)
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; linarith
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => rescale lam (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i))) with hf
  have hbd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i))) :=
    fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hβb i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hrestr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i) := by
    intro i ε hε
    set M := Desingularization.NonarchimedeanAnalysis.supNorm (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i)))
    have hM := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i)))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < M + 1)) hr1
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset
    intro I hI
    simp only [Set.mem_setOf_eq] at hI ⊢
    by_contra hdeg
    push_neg at hdeg
    have h1 : ‖coeff I (f i)‖ ≤ M * r ^ I.degree := by
      rw [hf, coeff_rescale, norm_mul, norm_pow, hlam]
      exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbd i) I) (pow_nonneg hr0.le _)
    have h2 : M * r ^ I.degree ≤ (M + 1) * r ^ N :=
      mul_le_mul (by linarith) (pow_le_pow_of_le_one hr0.le hr1.le hdeg.le) (pow_nonneg hr0.le _)
        (by linarith)
    have h3 : (M + 1) * r ^ N < ε := by
      have := mul_lt_mul_of_pos_left hN (by linarith : (0:ℝ) < M + 1)
      rwa [mul_div_cancel₀ _ (by linarith : (M + 1) ≠ 0)] at this
    linarith
  have hc : 0 < r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ := mul_pos (pow_pos hr0 _) (norm_pos_iff.2 hJ.1)
  have hjac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun i m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i))))‖ := by
    intro a ha
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => lam * a m := fun m => by
      rw [norm_mul, hlam]; exact (mul_le_of_le_one_right hr0.le (ha m)).trans_lt hr1
    have e : (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i)))) =
        lam • Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => lam * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Algebra.algebraMap_self,
        MvPowerSeries.map_id, RingHom.id_apply, hf, formalPartialDeriv_rescale, evalTsum_C_mul, evalTsum_rescale, formalPartialDeriv_sub_C]
    rw [e, Matrix.det_smul, det_formalPartialDeriv_eq_evalTsum_jacobian hβb hy, norm_mul, norm_pow, hlam, Fintype.card_fin,
      norm_evalTsum_of_hasConstantNorm hJ hy]
  have hZ := (hFZ P P j f _ hc hrestr hjac).1
  set F : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Fin j → P := fun δ m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m) / lam with hF
  refine Set.Finite.of_finite_image (f := F) (hZ.subset ?_) ?_
  · rintro _ ⟨δ, ⟨hδ, hδρ⟩, rfl⟩
    refine ⟨fun m => ?_, fun i => ?_⟩
    · rw [hF]
      simp only
      rw [norm_div, hlam, div_le_one hr0, evalTsum_zero_eq_constantCoeff]
      exact (norm_constantCoeff_le_displacement hδ.1 m).trans (hδρ.trans (le_max_left _ _))
    · simp only [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply, hf, evalTsum_rescale]
      have e : (fun m => lam * F δ m) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m) := funext fun m => by
        rw [hF]; simp only; field_simp
      rw [e]
      have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
      have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m) := inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ.1 h0D
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hyD (hβb i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
        ← evalTsum_comp hδ.1 h0D (hβb i), hδ.2.1 i, sub_self]
  · intro δ hδ δ' hδ' he
    have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
    refine eq_of_evalTsum_eq_of_comp_eq hβb hJ hδ.1.1 hδ'.1.1 (fun m => by rw [hδ.1.2.1, hδ'.1.2.1]) h0D
      (fun m => ?_)
    have := congr_fun he m
    simp only [hF] at this
    exact (div_left_inj' hlam0).1 this

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
