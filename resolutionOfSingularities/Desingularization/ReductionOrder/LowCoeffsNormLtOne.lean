import Desingularization.ReductionOrder.PowApproxByPullback
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma LowCoeffsNormLtOne.of_isCloseCoeffwise {M : ℕ} {x y : PowerSeries P} (hy : LowCoeffsNormLtOne M y) (h : IsCloseCoeffwise x y) : LowCoeffsNormLtOne M x :=
  fun n hn => by
    have e : PowerSeries.coeff n x = PowerSeries.coeff n (x - y) + PowerSeries.coeff n y := by
      rw [map_sub]; ring
    rw [e]
    exact norm_add_lt_one (h n) (hy n hn)

lemma LowCoeffsNormLtOne.add {M : ℕ} {x y : PowerSeries P} (hx : LowCoeffsNormLtOne M x) (hy : LowCoeffsNormLtOne M y) :
    LowCoeffsNormLtOne M (x + y) := fun n hn => by
  rw [map_add]
  exact norm_add_lt_one (hx n hn) (hy n hn)

lemma lowCoeffsNormLtOne_zero (M : ℕ) : LowCoeffsNormLtOne M (0 : PowerSeries P) := fun n _ => by simp

lemma LowCoeffsNormLtOne.sum {M : ℕ} {ι : Type*} (s : Finset ι) {x : ι → PowerSeries P}
    (h : ∀ i ∈ s, LowCoeffsNormLtOne M (x i)) : LowCoeffsNormLtOne M (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowCoeffsNormLtOne_zero M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma lowCoeffsNormLtOne_mul {M : ℕ} {u s : PowerSeries P} (hu : HasIntegralCoeffs u) (hu0 : ‖PowerSeries.constantCoeff u‖ < 1)
    (hs : HasIntegralCoeffs s) (hsM : LowCoeffsNormLtOne M s) : LowCoeffsNormLtOne (M + 1) (u * s) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_one _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos x.1 with h0 | h0
  · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    calc ‖PowerSeries.constantCoeff u‖ * ‖PowerSeries.coeff x.2 s‖
        ≤ ‖PowerSeries.constantCoeff u‖ * 1 :=
          mul_le_mul_of_nonneg_left (hs _) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hu0
  · calc ‖PowerSeries.coeff x.1 u‖ * ‖PowerSeries.coeff x.2 s‖
        ≤ 1 * ‖PowerSeries.coeff x.2 s‖ :=
          mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hsM _ (by omega)

lemma reductionOrder_eq_top_of_forall_lowCoeffsNormLtOne {x : PowerSeries P} (h : ∀ M, LowCoeffsNormLtOne M x) : reductionOrder x = ⊤ :=
  reductionOrder_eq_top_iff.2 fun n => h (n + 1) n (by omega)

section
variable {w : Fin j → PolydiscSeries j P} {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ}
variable {p : ℕ} (hq : IsQuotientPolydisc p w) (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
  (hU : ∀ m, HasIntegralCoeffs (U m)) (hr : PowApproxByPullback w q c) (hc : c < 1)
include hq hU0 hU hr hc

lemma lineRestriction_subst (hq1 : 1 ≤ q) {g : PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) :
    IsCloseCoeffwise (lineRestriction w U q c (subst w g)) ((subst U g) ^ q) := by
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr (hasIntegralCoeffs_subst hw hg)
  have hs : HasSubst U := hasSubst_of_constantCoeff_eq_zero hU0
  have hsw : HasSubst w := hasSubst_of_constantCoeff_eq_zero fun m => (hw m).2
  have e : subst w (g ^ q) = (subst w g) ^ q := subst_pow hsw g q
  have key : supNorm (subst w (chosenPowApprox w q c (subst w g)) - subst w (g ^ q)) ≤ c := by
    rw [e, ← neg_sub, supNorm_neg]; exact b1
  have := isCloseCoeffwise_subst_of_supNorm_subst_sub_le hq hU0 hU i1 (hasIntegralCoeffs_pow hg q) key hc
  unfold lineRestriction
  rwa [subst_pow hs] at this

lemma lineRestriction_C (hq1 : 1 ≤ q) {a : P} (ha : ‖a‖ ≤ 1) : IsCloseCoeffwise (lineRestriction w U q c (C a)) (C (a ^ q)) := by
  have := lineRestriction_subst hq hU0 hU hr hc hq1 (hasIntegralCoeffs_C (j := j) ha)
  rwa [subst_C (hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq), MvPowerSeries.subst_C, ← map_pow] at this

lemma lineRestriction_zero (hq1 : 1 ≤ q) : IsCloseCoeffwise (lineRestriction w U q c 0) 0 := by
  have := lineRestriction_C hq hU0 hU hr hc hq1 (a := 0) (by simp)
  rwa [map_zero, zero_pow (by omega), map_zero] at this

lemma one_le_norm_constantCoeff_lineRestriction_iff (hq1 : 1 ≤ q) {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    1 ≤ ‖PowerSeries.constantCoeff (lineRestriction w U q c f)‖ ↔ ‖constantCoeff f‖ = 1 := by
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hf
  have e1 : PowerSeries.constantCoeff (lineRestriction w U q c f) = constantCoeff (chosenPowApprox w q c f) :=
    constantCoeff_subst_of_constantCoeff_eq_zero hU0 _
  rw [e1]
  set x := constantCoeff f ^ q
  set y := constantCoeff (chosenPowApprox w q c f)
  have hxy : ‖x - y‖ < 1 := by
    have hb : HasBoundedCoeffs (f ^ q - subst w (chosenPowApprox w q c f)) :=
      hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hf q)) (hasBoundedCoeffs_subst hw (hasBoundedCoeffs_of_hasIntegralCoeffs i1))
    have := (norm_coeff_le_supNorm hb 0).trans b1
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_pow,
      constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hw m).2)] at this
    exact lt_of_le_of_lt this hc
  have hy1 : ‖y‖ ≤ 1 := by
    show ‖constantCoeff (chosenPowApprox w q c f)‖ ≤ 1
    rw [← coeff_zero_eq_constantCoeff_apply]; exact i1 0
  have hf1 : ‖constantCoeff f‖ ≤ 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0
  constructor
  · intro hy
    by_contra hne
    have hlt : ‖constantCoeff f‖ < 1 := lt_of_le_of_ne hf1 hne
    have hx : ‖x‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
    have hyx : y = x - (x - y) := by ring
    have := norm_add_lt_one hx (show ‖-(x - y)‖ < 1 by rw [norm_neg]; exact hxy)
    rw [← sub_eq_add_neg, ← hyx] at this
    linarith
  · intro h1
    have hx : ‖x‖ = 1 := by rw [norm_pow, h1, one_pow]
    have hyx : y = x - (x - y) := by ring
    rw [hyx, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hx]; exact hxy.ne'), hx]
    exact le_max_left _ _

lemma lineRestriction_add {k : ℕ} [Fact p.Prime] [CharP P p] (hqk : q = p ^ k) {f h : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f)
    (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) : IsCloseCoeffwise (lineRestriction w U q c (f + h)) (lineRestriction w U q c f + lineRestriction w U q c h) := by
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  have : CharP (PolydiscSeries j P) p := charP_of_injective_algebraMap (algebraMap P (PolydiscSeries j P)).injective p
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr (hasIntegralCoeffs_add hf hh)
  obtain ⟨i2, b2⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hf
  obtain ⟨i3, b3⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hh
  set Z := subst w (chosenPowApprox w q c (f + h))
  set a := subst w (chosenPowApprox w q c f)
  set b := subst w (chosenPowApprox w q c h)
  have iZ := hasIntegralCoeffs_subst hw i1
  have ia := hasIntegralCoeffs_subst hw i2
  have ib := hasIntegralCoeffs_subst hw i3
  have B : ∀ {g : PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g → HasBoundedCoeffs g := fun h => hasBoundedCoeffs_of_hasIntegralCoeffs h
  have e : Z - (a + b) = -((f + h) ^ q - Z) + (f ^ q - a) + (h ^ q - b) := by
    rw [hqk, add_pow_char_pow]; ring
  have key : supNorm (Z - (a + b)) ≤ c := by
    rw [e]
    refine (supNorm_add_le ?_ ?_).trans (max_le ((supNorm_add_le ?_ ?_).trans (max_le ?_ b2)) b3)
    · exact hasBoundedCoeffs_add (hasBoundedCoeffs_neg (B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_add hf hh) q) iZ)))
        (B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow hf q) ia))
    · exact B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow hh q) ib)
    · exact hasBoundedCoeffs_neg (B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_add hf hh) q) iZ))
    · exact B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow hf q) ia)
    · rw [supNorm_neg]; exact b1
  have hsw : HasSubst w := hasSubst_of_constantCoeff_eq_zero fun m => (hw m).2
  have := isCloseCoeffwise_subst_of_supNorm_subst_sub_le hq hU0 hU i1 (hasIntegralCoeffs_add i2 i3) (by rw [subst_add hsw]; exact key) hc
  have hs : HasSubst U := hasSubst_of_constantCoeff_eq_zero hU0
  unfold lineRestriction
  rwa [subst_add hs] at this

end

end Desingularization.NilpotentDerivations.OrderIdeals
