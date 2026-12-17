import Desingularization.LogResolution.UniformizationStates.WeightedCoeffBound
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

lemma exists_isAdmissibleSubst_translateSubst {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) ∧
    ∀ m, ‖a m‖ ≤ ρ := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  exact ⟨ρ, h0, h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le h, h⟩

noncomputable def recentre (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h))
    (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : K →ₐ[k] MvPowerSeries (Fin n) P where
  toFun h := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  map_mul' x y := by
    obtain ⟨ρ, h0, h1, hτ, -⟩ := exists_isAdmissibleSubst_translateSubst ha
    rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ h0 h1 (hb x) (hb y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  map_add' x y := by
    obtain ⟨ρ, h0, h1, hτ, -⟩ := exists_isAdmissibleSubst_translateSubst ha
    rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ h0 h1 (hb x) (hb y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ (algebraMap k K c)) = _
    rw [Φ.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma recentre_apply (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h))
    (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (h : K) : recentre Φ hb a ha h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h) := rfl

lemma evalTsum_zero {f : MvPowerSeries (Fin n) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin n → P) I = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm)]
      simp [zero_pow hm]
    rw [this, mul_zero]

lemma comp_sum_smul {ρ : ℝ} {τ : Fin n → MvPowerSeries (Fin n) P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries (Fin n) P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ s, c s • f s) = ∑ s, c s • Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f s) := by
  classical
  have : ∀ s : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ s ∈ s, c s • f s) = ∑ s ∈ s, c s • Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f s) ∧
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ s, c s • f s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]
    | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht]
      have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c t • f t) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf t)
      refine ⟨?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hb1 ih.2⟩
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ h0 h1 hb1 ih.2, ih.1, smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, ← smul_eq_C_mul]
  exact (this _).1

omit [Algebra k P] [CompleteSpace P] in
lemma degree_le_of_isInBox {p N : ℕ} {J : Fin n →₀ ℕ} (hJ : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p N J) : J.degree ≤ n * p ^ N := by
  classical
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, J i ≤ ∑ _i : Fin n, p ^ N := Finset.sum_le_sum fun i _ => (hJ i).le
    _ = n * p ^ N := by simp

omit [Algebra k P] [CompleteSpace P] in
theorem exists_coeffEqOnBox_X_sum_smul_prod_pow {p N : ℕ} (hp : 1 ≤ p) (Y : Fin n → MvPowerSeries (Fin n) P) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hY : ∀ K, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p N K → ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (Y i - X i) δ 1 K) (m : Fin n) :
    ∃ σ : {J // J ∈ Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.boxExponents p N n} → P, (∀ J, ‖σ J‖ ≤ 1) ∧
      Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p N (X m) (∑ J, σ J • ∏ i, Y i ^ J.1 i) := by
  classical
  set ι := {J // J ∈ Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.boxExponents p N n}
  set Ψ : Matrix ι ι P := fun K J => coeff K.1 (∏ i, Y i ^ J.1 i)
  have hΨ : ∀ K J, ‖Ψ K J - (1 : Matrix ι ι P) K J‖ ≤ δ := by
    intro K J
    have hK : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p N K.1 := (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_boxExponents K.1).1 K.2
    have h1 : (1 : Matrix ι ι P) K J = coeff K.1 (∏ i, (X i : MvPowerSeries (Fin n) P) ^ J.1 i) := by
      rw [← Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.monomial_one_eq_prod_X_pow, coeff_monomial, Matrix.one_apply]
      by_cases h : K = J
      · subst h; simp
      · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
    rw [h1]
    show ‖coeff K.1 (∏ i, Y i ^ J.1 i) - coeff K.1 (∏ i, (X i : MvPowerSeries (Fin n) P) ^ J.1 i)‖ ≤ δ
    rw [← map_sub]
    have hYb : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (Y i) 1 1 K.1 := fun i => by
      have := (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.hasWeightedCoeffBound_X (P := P) K.1 i).add_of_common_bound (fun K' hK' => ((hY K.1 hK i K' hK').trans (by simp; linarith)) :
        Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (Y i - X i) 1 1 K.1)
      simpa using this
    have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.prod_pow_sub hδ0 hYb (fun i => Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.hasWeightedCoeffBound_X K.1 i) (hY K.1 hK) J.1 Finset.univ K.1 le_rfl
    simpa using this
  obtain ⟨hunit, hinv⟩ := isUnit_det_and_norm_inv_le_one Ψ hδ0 hδ hΨ
  set e : ι → P := fun K => coeff K.1 (X m : MvPowerSeries (Fin n) P)
  set σ : ι → P := Matrix.mulVec Ψ⁻¹ e
  refine ⟨σ, fun J => ?_, fun K hK => ?_⟩
  · simp only [σ, Matrix.mulVec, dotProduct]
    refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ zero_le_one fun K _ => ?_
    rw [norm_mul]
    refine mul_le_one₀ (hinv J K) (norm_nonneg _) ?_
    simp only [e, coeff_X]; split_ifs <;> simp
  · set K' : ι := ⟨K, (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_boxExponents K).2 hK⟩
    have h1 : coeff K (∑ J, σ J • ∏ i, Y i ^ J.1 i) = (Matrix.mulVec Ψ σ) K' := by
      simp only [map_sum, coeff_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Ψ]
      exact Finset.sum_congr rfl fun J _ => mul_comm _ _
    rw [h1]
    simp only [σ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ψ hunit, Matrix.one_mulVec, e]
    rfl

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
