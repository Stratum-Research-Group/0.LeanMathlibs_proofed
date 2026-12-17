import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ChangeOfVariables
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma HasSmallLowOrderCoeffs.of_norm {M : ℕ} {x y : PowerSeries P} (hy : HasSmallLowOrderCoeffs M y) (h : normalizedRadius x y) : HasSmallLowOrderCoeffs M x :=
  fun n hn => by
    have e : PowerSeries.coeff n x = PowerSeries.coeff n (x - y) + PowerSeries.coeff n y := by
      rw [map_sub]; ring
    rw [e]; exact norm_add_lt (h n) (hy n hn)

lemma HasSmallLowOrderCoeffs.add {M : ℕ} {x y : PowerSeries P} (hx : HasSmallLowOrderCoeffs M x) (hy : HasSmallLowOrderCoeffs M y) :
    HasSmallLowOrderCoeffs M (x + y) := fun n hn => by rw [map_add]; exact norm_add_lt (hx n hn) (hy n hn)

lemma isSmallLowOrder_zero (M : ℕ) : HasSmallLowOrderCoeffs M (0 : PowerSeries P) := fun n _ => by simp

lemma HasSmallLowOrderCoeffs.sum {M : ℕ} {ι : Type*} (s : Finset ι) {x : ι → PowerSeries P}
    (h : ∀ i ∈ s, HasSmallLowOrderCoeffs M (x i)) : HasSmallLowOrderCoeffs M (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmallLowOrder_zero M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isSmallLowOrder_mul {M : ℕ} {u s : PowerSeries P} (hu : IsIntegralPolynomial u) (hu0 : ‖PowerSeries.constantCoeff u‖ < 1)
    (hs : IsIntegralPolynomial s) (hsM : HasSmallLowOrderCoeffs M s) : HasSmallLowOrderCoeffs (M + 1) (u * s) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos x.1 with h0 | h0
  · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    calc ‖PowerSeries.constantCoeff u‖ * ‖PowerSeries.coeff x.2 s‖ ≤ ‖PowerSeries.constantCoeff u‖ * 1 :=
          mul_le_mul_of_nonneg_left (hs _) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hu0
  · calc ‖PowerSeries.coeff x.1 u‖ * ‖PowerSeries.coeff x.2 s‖ ≤ 1 * ‖PowerSeries.coeff x.2 s‖ :=
          mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hsM _ (by omega)

lemma isSmallLowOrder_top {x : PowerSeries P} (h : ∀ M, HasSmallLowOrderCoeffs M x) : polynomialOrder x = ⊤ :=
  order_eq_top.2 fun n => h (n + 1) n (by omega)

section
variable {w : Fin j → series j P} {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ}
variable {p : ℕ} (hq : IsQuotient p w) (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
  (hU : ∀ m, IsIntegralPolynomial (U m)) (hr : radius w q c) (hc : c < 1)
include hq hU0 hU hr hc

lemma psi_subst (hq1 : 1 ≤ q) {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) :
    normalizedRadius (psi w U q c (subst w g)) ((subst U g) ^ q) := by
  have hw := hasWeight_of hq
  obtain ⟨i1, b1⟩ := factorization_spec hr (isIntegral_subst hw hg)
  have hs : HasSubst U := hasSubst_C hU0
  have hsw : HasSubst w := hasSubst_C fun m => (hw m).2
  have e : subst w (g ^ q) = (subst w g) ^ q := subst_pow hsw g q
  have key : supNorm (subst w (generatingFunction w q c (subst w g)) - subst w (g ^ q)) ≤ c := by
    rw [e, ← neg_sub, supNorm_neg]; exact b1
  have := exists_close_approximation hq hU0 hU i1 (isIntegral_pow hg q) key hc
  unfold psi; rwa [subst_pow hs] at this

lemma psi_C (hq1 : 1 ≤ q) {a : P} (ha : ‖a‖ ≤ 1) : normalizedRadius (psi w U q c (C a)) (C (a ^ q)) := by
  have := psi_subst hq hU0 hU hr hc hq1 (isIntegral_C (j := j) ha)
  rwa [subst_C (hasWeight_of hq), MvPowerSeries.subst_C, ← map_pow] at this

lemma psi_zero (hq1 : 1 ≤ q) : normalizedRadius (psi w U q c 0) 0 := by
  have := psi_C hq hU0 hU hr hc hq1 (a := 0) (by simp)
  rwa [map_zero, zero_pow (by omega), map_zero] at this

lemma psi_const (hq1 : 1 ≤ q) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) :
    1 ≤ ‖PowerSeries.constantCoeff (psi w U q c f)‖ ↔ ‖constantCoeff f‖ = 1 := by
  have hw := hasWeight_of hq
  obtain ⟨i1, b1⟩ := factorization_spec hr hf
  have e1 : PowerSeries.constantCoeff (psi w U q c f) = constantCoeff (generatingFunction w q c f) := constantCoeff_subst hU0 _
  rw [e1]
  set x := constantCoeff f ^ q
  set y := constantCoeff (generatingFunction w q c f)
  have hxy : ‖x - y‖ < 1 := by
    have hb : IsBounded (f ^ q - subst w (generatingFunction w q c f)) :=
      hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isIntegral (isIntegral_pow hf q)) (isBounded_subst hw (hasBoundedCoeffs_of_isIntegral i1))
    have := (norm_coeff_le_supNorm hb 0).trans b1
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_pow, constantCoeff_subst (fun m => (hw m).2)] at this
    exact lt_of_le_of_lt this hc
  have hy1 : ‖y‖ ≤ 1 := by
    show ‖constantCoeff (generatingFunction w q c f)‖ ≤ 1; rw [← coeff_zero_eq_constantCoeff_apply]; exact i1 0
  have hf1 : ‖constantCoeff f‖ ≤ 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0
  constructor
  · intro hy
    by_contra hne
    have hlt : ‖constantCoeff f‖ < 1 := lt_of_le_of_ne hf1 hne
    have hx : ‖x‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
    have hyx : y = x - (x - y) := by ring
    have := norm_add_lt hx (show ‖-(x - y)‖ < 1 by rw [norm_neg]; exact hxy)
    rw [← sub_eq_add_neg, ← hyx] at this
    linarith
  · intro h1
    have hx : ‖x‖ = 1 := by rw [norm_pow, h1, one_pow]
    have hyx : y = x - (x - y) := by ring
    rw [hyx, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hx]; exact hxy.ne'), hx]
    exact le_max_left _ _

lemma psi_add {k : ℕ} [Fact p.Prime] [CharP P p] (hqk : q = p ^ k) {f h : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f)
    (hh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral h) : normalizedRadius (psi w U q c (f + h)) (psi w U q c f + psi w U q c h) := by
  have hw := hasWeight_of hq
  have : CharP (series j P) p := charP_of_injective_algebraMap (algebraMap P (series j P)).injective p
  obtain ⟨i1, b1⟩ := factorization_spec hr (isIntegral_add hf hh)
  obtain ⟨i2, b2⟩ := factorization_spec hr hf
  obtain ⟨i3, b3⟩ := factorization_spec hr hh
  set Z := subst w (generatingFunction w q c (f + h))
  set a := subst w (generatingFunction w q c f)
  set b := subst w (generatingFunction w q c h)
  have iZ := isIntegral_subst hw i1; have ia := isIntegral_subst hw i2; have ib := isIntegral_subst hw i3
  have B : ∀ {g : series j P}, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g → IsBounded g := fun h => hasBoundedCoeffs_of_isIntegral h
  have e : Z - (a + b) = -((f + h) ^ q - Z) + (f ^ q - a) + (h ^ q - b) := by
    rw [hqk, add_pow_char_pow]; ring
  have key : supNorm (Z - (a + b)) ≤ c := by
    rw [e]
    refine (supNorm_add_le ?_ ?_).trans (max_le ((supNorm_add_le ?_ ?_).trans (max_le ?_ b2)) b3)
    · exact hasBoundedCoeffs_add (hasBoundedCoeffs_neg (B (isIntegral_sub (isIntegral_pow (isIntegral_add hf hh) q) iZ)))
        (B (isIntegral_sub (isIntegral_pow hf q) ia))
    · exact B (isIntegral_sub (isIntegral_pow hh q) ib)
    · exact hasBoundedCoeffs_neg (B (isIntegral_sub (isIntegral_pow (isIntegral_add hf hh) q) iZ))
    · exact B (isIntegral_sub (isIntegral_pow hf q) ia)
    · rw [supNorm_neg]; exact b1
  have hsw : HasSubst w := hasSubst_C fun m => (hw m).2
  have := exists_close_approximation hq hU0 hU i1 (isIntegral_add i2 i3) (by rw [subst_add hsw]; exact key) hc
  have hs : HasSubst U := hasSubst_C hU0
  unfold psi; rwa [subst_add hs] at this

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
