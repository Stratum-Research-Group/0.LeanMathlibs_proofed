import Desingularization.CompleteValuedFields.SupNormMul

open MvPowerSeries Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

variable {n : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {r : ℝ}

noncomputable def weightedSupNorm (r : ℝ) (f : MvPowerSeries (Fin n) E) : ℝ :=
  ⨆ I : Fin n →₀ ℕ, ‖coeff I f‖ * r ^ I.degree

lemma norm_coeff_mul_pow_le_supNorm {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (I : Fin n →₀ ℕ) : ‖coeff I f‖ * r ^ I.degree ≤ supNorm f :=
  (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans (norm_coeff_le_supNorm hf I)

lemma bddAbove_range_norm_coeff_mul_pow {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    BddAbove (Set.range fun I : Fin n →₀ ℕ => ‖coeff I f‖ * r ^ I.degree) :=
  ⟨supNorm f, by rintro _ ⟨I, rfl⟩; exact norm_coeff_mul_pow_le_supNorm hf hr0 hr1 I⟩

lemma le_weightedSupNorm {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (I : Fin n →₀ ℕ) : ‖coeff I f‖ * r ^ I.degree ≤ weightedSupNorm r f :=
  le_ciSup (bddAbove_range_norm_coeff_mul_pow hf hr0 hr1) I

lemma weightedSupNorm_le {f : MvPowerSeries (Fin n) E} {C : ℝ} (h : ∀ I : Fin n →₀ ℕ, ‖coeff I f‖ * r ^ I.degree ≤ C) :
    weightedSupNorm r f ≤ C := ciSup_le h

lemma weightedSupNorm_nonneg (hr0 : 0 ≤ r) (f : MvPowerSeries (Fin n) E) : 0 ≤ weightedSupNorm r f :=
  Real.iSup_nonneg fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)

lemma weightedSupNorm_zero : weightedSupNorm r (0 : MvPowerSeries (Fin n) E) = 0 := by simp [weightedSupNorm]

lemma weightedSupNorm_eq_zero {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    weightedSupNorm r f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext I
    have h1 := le_weightedSupNorm hf hr0.le hr1 I
    rw [h] at h1
    have h2 : ‖coeff I f‖ * r ^ I.degree = 0 :=
      le_antisymm h1 (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
    rcases mul_eq_zero.1 h2 with h3 | h3
    · simpa using h3
    · exact absurd h3 (pow_pos hr0 _).ne'
  · rintro rfl; exact weightedSupNorm_zero

lemma weightedSupNorm_add_le_max (hr0 : 0 ≤ r) (f g : MvPowerSeries (Fin n) E) (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g)
    (hr1 : r ≤ 1) : weightedSupNorm r (f + g) ≤ max (weightedSupNorm r f) (weightedSupNorm r g) := by
  refine weightedSupNorm_le fun I => ?_
  rw [map_add]
  calc ‖coeff I f + coeff I g‖ * r ^ I.degree
      ≤ max ‖coeff I f‖ ‖coeff I g‖ * r ^ I.degree :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr0 _)
    _ = max (‖coeff I f‖ * r ^ I.degree) (‖coeff I g‖ * r ^ I.degree) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr0 _)
    _ ≤ _ := max_le_max (le_weightedSupNorm hf hr0 hr1 I) (le_weightedSupNorm hg hr0 hr1 I)

lemma weightedSupNorm_mul_le {f g : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : weightedSupNorm r (f * g) ≤ weightedSupNorm r f * weightedSupNorm r g := by
  refine weightedSupNorm_le fun K => ?_
  have hK : 0 < r ^ K.degree := pow_pos hr0 _
  rw [← le_div_iff₀ hK, coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg (weightedSupNorm_nonneg hr0.le f) (weightedSupNorm_nonneg hr0.le g)) hK.le) fun x hx => ?_
  rw [le_div_iff₀ hK, norm_mul]
  have hx' : x.1 + x.2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [← hx', map_add, pow_add]
  calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ * (r ^ x.1.degree * r ^ x.2.degree)
      = (‖coeff x.1 f‖ * r ^ x.1.degree) * (‖coeff x.2 g‖ * r ^ x.2.degree) := by ring
    _ ≤ weightedSupNorm r f * weightedSupNorm r g := mul_le_mul (le_weightedSupNorm hf hr0.le hr1 _) (le_weightedSupNorm hg hr0.le hr1 _)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) (weightedSupNorm_nonneg hr0.le f)

lemma weightedSupNorm_one_eq_supNorm (f : MvPowerSeries (Fin n) E) : weightedSupNorm 1 f = supNorm f := by
  simp [weightedSupNorm, supNorm]

lemma weightedSupNorm_eq_weightedCoeffNorm {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 < r) (hr1 : r ≤ 1) {I : Fin n →₀ ℕ}
    (hI : ∀ J, weightedCoeffNorm r f J ≤ weightedCoeffNorm r f I) : weightedSupNorm r f = weightedCoeffNorm r f I :=
  le_antisymm (weightedSupNorm_le hI) (le_weightedSupNorm hf hr0.le hr1 I)

theorem weightedSupNorm_mul {f g : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : weightedSupNorm r (f * g) = weightedSupNorm r f * weightedSupNorm r g := by
  refine le_antisymm (weightedSupNorm_mul_le hf hg hr0 hr1) ?_
  rcases hr1.lt_or_eq with hr | rfl
  · rcases eq_or_ne f 0 with rfl | hf0
    · simp [weightedSupNorm_zero]
    rcases eq_or_ne g 0 with rfl | hg0
    · simp [weightedSupNorm_zero]
    obtain ⟨I, hI⟩ := exists_max_weightedCoeffNorm hf hf0 hr0 hr
    obtain ⟨J, hJ⟩ := exists_max_weightedCoeffNorm hg hg0 hr0 hr
    have heq : ‖coeff (I + J) (f * g)‖ = ‖coeff I f * coeff J g‖ := by
      rw [coeff_mul]
      refine IsNonarchimedean.apply_sum_eq_of_lt _ IsUltrametricDist.isNonarchimedean_norm
        norm_neg (k := (I, J)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) ?_
      intro p hp hne
      exact norm_coeff_mul_lt_of_weightedCoeffNorm_max hr0 hI hJ p (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) hne
    rw [weightedSupNorm_eq_weightedCoeffNorm hf hr0 hr1 hI.2.1, weightedSupNorm_eq_weightedCoeffNorm hg hr0 hr1 hJ.2.1]
    calc weightedCoeffNorm r f I * weightedCoeffNorm r g J = ‖coeff (I + J) (f * g)‖ * r ^ (I + J).degree := by
          rw [heq, map_add, pow_add, norm_mul]; simp only [weightedCoeffNorm]; ring
      _ ≤ _ := le_weightedSupNorm (hasBoundedCoeffs_mul hf hg) hr0.le hr1 _
  · rw [weightedSupNorm_one_eq_supNorm, weightedSupNorm_one_eq_supNorm, weightedSupNorm_one_eq_supNorm, supNorm_mul hf hg]

theorem weightedSupNorm_pow {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    weightedSupNorm r (f ^ k) = weightedSupNorm r f ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine le_antisymm (weightedSupNorm_le fun I => ?_) ?_
    · rw [coeff_one]; split_ifs with h
      · subst h; simp
      · simp
    · simpa using le_weightedSupNorm (f := (1 : MvPowerSeries (Fin n) E)) hasBoundedCoeffs_one hr0.le hr1 0
  | succ k ih => rw [pow_succ, weightedSupNorm_mul (hasBoundedCoeffs_pow hf k) hf hr0 hr1, ih, pow_succ]

lemma weightedSupNorm_one (hr0 : 0 < r) (hr1 : r ≤ 1) : weightedSupNorm r (1 : MvPowerSeries (Fin n) E) = 1 := by
  simpa using weightedSupNorm_pow (f := (1 : MvPowerSeries (Fin n) E)) hasBoundedCoeffs_one hr0 hr1 0

end Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm
