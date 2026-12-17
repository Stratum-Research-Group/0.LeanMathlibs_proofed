import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormMultiplicative
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm

variable {n : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {r : ℝ}

noncomputable def WeightSpace (r : ℝ) (f : MvPowerSeries (Fin n) E) : ℝ :=
  ⨆ I : Fin n →₀ ℕ, ‖coeff I f‖ * r ^ I.degree

lemma monomialWeight_le_iSup {f : MvPowerSeries (Fin n) E} (hf : IsBounded f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (I : Fin n →₀ ℕ) : ‖coeff I f‖ * r ^ I.degree ≤ supNorm f :=
  (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans (norm_coeff_le_supNorm hf I)

lemma bddAbove_weight {f : MvPowerSeries (Fin n) E} (hf : IsBounded f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    BddAbove (Set.range fun I : Fin n →₀ ℕ => ‖coeff I f‖ * r ^ I.degree) :=
  ⟨supNorm f, by rintro _ ⟨I, rfl⟩; exact monomialWeight_le_iSup hf hr0 hr1 I⟩

lemma le_weight {f : MvPowerSeries (Fin n) E} (hf : IsBounded f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (I : Fin n →₀ ℕ) : ‖coeff I f‖ * r ^ I.degree ≤ WeightSpace r f :=
  le_ciSup (bddAbove_weight hf hr0 hr1) I

lemma weight_le {f : MvPowerSeries (Fin n) E} {C : ℝ} (h : ∀ I : Fin n →₀ ℕ, ‖coeff I f‖ * r ^ I.degree ≤ C) :
    WeightSpace r f ≤ C := ciSup_le h

lemma weight_nonneg (hr0 : 0 ≤ r) (f : MvPowerSeries (Fin n) E) : 0 ≤ WeightSpace r f :=
  Real.iSup_nonneg fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)

lemma weight_zero : WeightSpace r (0 : MvPowerSeries (Fin n) E) = 0 := by simp [WeightSpace]

lemma weight_eq_zero {f : MvPowerSeries (Fin n) E} (hf : IsBounded f) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    WeightSpace r f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext I
    have h1 := le_weight hf hr0.le hr1 I
    rw [h] at h1
    have h2 : ‖coeff I f‖ * r ^ I.degree = 0 :=
      le_antisymm h1 (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
    rcases mul_eq_zero.1 h2 with h3 | h3
    · simpa using h3
    · exact absurd h3 (pow_pos hr0 _).ne'
  · rintro rfl; exact weight_zero

lemma weight_add_le (hr0 : 0 ≤ r) (f g : MvPowerSeries (Fin n) E) (hf : IsBounded f) (hg : IsBounded g)
    (hr1 : r ≤ 1) : WeightSpace r (f + g) ≤ max (WeightSpace r f) (WeightSpace r g) := by
  refine weight_le fun I => ?_
  rw [map_add]
  calc ‖coeff I f + coeff I g‖ * r ^ I.degree
      ≤ max ‖coeff I f‖ ‖coeff I g‖ * r ^ I.degree :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr0 _)
    _ = max (‖coeff I f‖ * r ^ I.degree) (‖coeff I g‖ * r ^ I.degree) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr0 _)
    _ ≤ _ := max_le_max (le_weight hf hr0 hr1 I) (le_weight hg hr0 hr1 I)

lemma weight_mul_le {f g : MvPowerSeries (Fin n) E} (hf : IsBounded f) (hg : IsBounded g) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : WeightSpace r (f * g) ≤ WeightSpace r f * WeightSpace r g := by
  refine weight_le fun K => ?_
  have hK : 0 < r ^ K.degree := pow_pos hr0 _
  rw [← le_div_iff₀ hK, coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg (weight_nonneg hr0.le f) (weight_nonneg hr0.le g)) hK.le) fun x hx => ?_
  rw [le_div_iff₀ hK, norm_mul]
  have hx' : x.1 + x.2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [← hx', map_add, pow_add]
  calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ * (r ^ x.1.degree * r ^ x.2.degree)
      = (‖coeff x.1 f‖ * r ^ x.1.degree) * (‖coeff x.2 g‖ * r ^ x.2.degree) := by ring
    _ ≤ WeightSpace r f * WeightSpace r g := mul_le_mul (le_weight hf hr0.le hr1 _) (le_weight hg hr0.le hr1 _)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) (weight_nonneg hr0.le f)

lemma weight_one_eq_iSup (f : MvPowerSeries (Fin n) E) : WeightSpace 1 f = supNorm f := by
  simp [WeightSpace, supNorm]

lemma weight_eq_monomialWeight {f : MvPowerSeries (Fin n) E} (hf : IsBounded f) (hr0 : 0 < r) (hr1 : r ≤ 1) {I : Fin n →₀ ℕ}
    (hI : ∀ J, weight r f J ≤ weight r f I) : WeightSpace r f = weight r f I :=
  le_antisymm (weight_le hI) (le_weight hf hr0.le hr1 I)

theorem weight_mul {f g : MvPowerSeries (Fin n) E} (hf : IsBounded f) (hg : IsBounded g) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : WeightSpace r (f * g) = WeightSpace r f * WeightSpace r g := by
  refine le_antisymm (weight_mul_le hf hg hr0 hr1) ?_
  rcases hr1.lt_or_eq with hr | rfl
  · rcases eq_or_ne f 0 with rfl | hf0
    · simp [weight_zero]
    rcases eq_or_ne g 0 with rfl | hg0
    · simp [weight_zero]
    obtain ⟨I, hI⟩ := exists_max_weight hf hf0 hr0 hr
    obtain ⟨J, hJ⟩ := exists_max_weight hg hg0 hr0 hr
    have heq : ‖coeff (I + J) (f * g)‖ = ‖coeff I f * coeff J g‖ := by
      rw [coeff_mul]
      refine IsNonarchimedean.apply_sum_eq_of_lt _ IsUltrametricDist.isNonarchimedean_norm
        norm_neg (k := (I, J)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) ?_
      intro p hp hne
      exact weight_mul_lt hr0 hI hJ p (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) hne
    rw [weight_eq_monomialWeight hf hr0 hr1 hI.2.1, weight_eq_monomialWeight hg hr0 hr1 hJ.2.1]
    calc weight r f I * weight r g J = ‖coeff (I + J) (f * g)‖ * r ^ (I + J).degree := by
          rw [heq, map_add, pow_add, norm_mul]; simp only [weight]; ring
      _ ≤ _ := le_weight (hasBoundedCoeffs_mul hf hg) hr0.le hr1 _
  · rw [weight_one_eq_iSup, weight_one_eq_iSup, weight_one_eq_iSup, supNorm_mul hf hg]

theorem weight_pow {f : MvPowerSeries (Fin n) E} (hf : IsBounded f) (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    WeightSpace r (f ^ k) = WeightSpace r f ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine le_antisymm (weight_le fun I => ?_) ?_
    · rw [coeff_one]; split_ifs with h
      · subst h; simp
      · simp
    · simpa using le_weight (f := (1 : MvPowerSeries (Fin n) E)) hasBoundedCoeffs_one hr0.le hr1 0
  | succ k ih => rw [pow_succ, weight_mul (hasBoundedCoeffs_pow hf k) hf hr0 hr1, ih, pow_succ]

lemma weight_one (hr0 : 0 < r) (hr1 : r ≤ 1) : WeightSpace r (1 : MvPowerSeries (Fin n) E) = 1 := by
  simpa using weight_pow (f := (1 : MvPowerSeries (Fin n) E)) hasBoundedCoeffs_one hr0 hr1 0

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm
