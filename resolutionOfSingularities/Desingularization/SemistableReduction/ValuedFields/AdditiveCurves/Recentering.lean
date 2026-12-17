import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DeterminantNearOne
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

lemma isAdmissible_of_mem {a : Fin n → P} (ha : GlobalFrames.IsInDomain a) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissible ρ (recenter a) ∧
    ∀ m, ‖a m‖ ≤ ρ := by
  obtain ⟨ρ, h0, h1, h⟩ := exists_radius ha
  exact ⟨ρ, h0, h1, isAdmissible_recenter h1.le h, h⟩

noncomputable def recenter (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, IsBounded (Φ h))
    (a : Fin n → P) (ha : GlobalFrames.IsInDomain a) : K →ₐ[k] MvPowerSeries (Fin n) P where
  toFun h := GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (Φ h)
  map_one' := by rw [map_one, comp_one]
  map_mul' x y := by
    obtain ⟨ρ, h0, h1, hτ, -⟩ := isAdmissible_of_mem ha
    rw [map_mul, comp_mul hτ h0 h1 (hb x) (hb y)]
  map_zero' := by rw [map_zero, comp_zero]
  map_add' x y := by
    obtain ⟨ρ, h0, h1, hτ, -⟩ := isAdmissible_of_mem ha
    rw [map_add, comp_add hτ h0 h1 (hb x) (hb y)]
  commutes' c := by
    show GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (Φ (algebraMap k K c)) = _
    rw [Φ.commutes, MvPowerSeries.algebraMap_apply, comp_C]

lemma recenter_apply (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, IsBounded (Φ h))
    (a : Fin n → P) (ha : GlobalFrames.IsInDomain a) (h : K) : recenter Φ hb a ha h = GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (Φ h) := rfl

lemma evalAt_zero {f : MvPowerSeries (Fin n) P} (hf : IsBounded f) :
    evalAt (0 : Fin n → P) f = constantCoeff f := by
  classical
  rw [eval_eq_tsum, tsum_eq_single 0]
  · simp [monomial_zero, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : Fin n → P) I = 0 := by
      rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm)]
      simp [zero_pow hm]
    rw [this, mul_zero]

lemma sum_le_sum_of_termwise {ρ : ℝ} {τ : Fin n → MvPowerSeries (Fin n) P} (hτ : IsAdmissible ρ τ) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries (Fin n) P) (hf : ∀ s, IsBounded (f s)) :
    GlobalFrames.comparison τ (∑ s, c s • f s) = ∑ s, c s • GlobalFrames.comparison τ (f s) := by
  classical
  have : ∀ s : Finset (Fin r), GlobalFrames.comparison τ (∑ s ∈ s, c s • f s) = ∑ s ∈ s, c s • GlobalFrames.comparison τ (f s) ∧
      IsBounded (∑ s ∈ s, c s • f s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [comp_zero, hasBoundedCoeffs_zero]
    | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht]
      have hb1 : IsBounded (c t • f t) := hasBoundedCoeffs_smul _ (hf t)
      refine ⟨?_, hasBoundedCoeffs_add hb1 ih.2⟩
      rw [comp_add hτ h0 h1 hb1 ih.2, ih.1, smul_eq_C_mul, comp_C_mul, ← smul_eq_C_mul]
  exact (this _).1

omit [Algebra k P] [CompleteSpace P] in
lemma degree_le_of_bound {p N : ℕ} {J : Fin n →₀ ℕ} (hJ : box p N J) : J.degree ≤ n * p ^ N := by
  classical
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, J i ≤ ∑ _i : Fin n, p ^ N := Finset.sum_le_sum fun i _ => (hJ i).le
    _ = n * p ^ N := by simp

omit [Algebra k P] [CompleteSpace P] in
theorem span_perturbation_eq {p N : ℕ} (hp : 1 ≤ p) (Y : Fin n → MvPowerSeries (Fin n) P) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hY : ∀ K, box p N K → ∀ i, WeightedBox (Y i - X i) δ 1 K) (m : Fin n) :
    ∃ σ : {J // J ∈ boxFamily p N n} → P, (∀ J, ‖σ J‖ ≤ 1) ∧
      BoxEquiv p N (X m) (∑ J, σ J • ∏ i, Y i ^ J.1 i) := by
  classical
  set ι := {J // J ∈ boxFamily p N n}
  set Ψ : Matrix ι ι P := fun K J => coeff K.1 (∏ i, Y i ^ J.1 i)
  have hΨ : ∀ K J, ‖Ψ K J - (1 : Matrix ι ι P) K J‖ ≤ δ := by
    intro K J
    have hK : box p N K.1 := (mem_box K.1).1 K.2
    have h1 : (1 : Matrix ι ι P) K J = coeff K.1 (∏ i, (X i : MvPowerSeries (Fin n) P) ^ J.1 i) := by
      rw [← monomial_eq_prod, coeff_monomial, Matrix.one_apply]
      by_cases h : K = J
      · subst h; simp
      · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
    rw [h1]
    show ‖coeff K.1 (∏ i, Y i ^ J.1 i) - coeff K.1 (∏ i, (X i : MvPowerSeries (Fin n) P) ^ J.1 i)‖ ≤ δ
    rw [← _root_.map_sub]
    have hYb : ∀ i, WeightedBox (Y i) 1 1 K.1 := fun i => by
      have := (WeightedBox.of_X (P := P) K.1 i).add (fun K' hK' => ((hY K.1 hK i K' hK').trans (by simp; linarith)) :
        WeightedBox (Y i - X i) 1 1 K.1)
      simpa using this
    have := WeightedBox.prod_sub hδ0 hYb (fun i => WeightedBox.of_X K.1 i) (hY K.1 hK) J.1 Finset.univ K.1 le_rfl
    simpa using this
  obtain ⟨hunit, hinv⟩ := inv_of_near_one Ψ hδ0 hδ hΨ
  set e : ι → P := fun K => coeff K.1 (X m : MvPowerSeries (Fin n) P)
  set σ : ι → P := Matrix.mulVec Ψ⁻¹ e
  refine ⟨σ, fun J => ?_, fun K hK => ?_⟩
  · simp only [σ, Matrix.mulVec, dotProduct]
    refine sum_le _ _ zero_le_one fun K _ => ?_
    rw [norm_mul]
    refine mul_le_one₀ (hinv J K) (_root_.norm_nonneg _) ?_
    simp only [e, coeff_X]; split_ifs <;> simp
  · set K' : ι := ⟨K, (mem_box K).2 hK⟩
    have h1 : coeff K (∑ J, σ J • ∏ i, Y i ^ J.1 i) = (Matrix.mulVec Ψ σ) K' := by
      simp only [map_sum, coeff_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Ψ]
      exact Finset.sum_congr rfl fun J _ => mul_comm _ _
    rw [h1]
    simp only [σ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ψ hunit, Matrix.one_mulVec, e]
    rfl

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
