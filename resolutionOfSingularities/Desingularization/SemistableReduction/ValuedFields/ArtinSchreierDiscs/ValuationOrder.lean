import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SmallLowOrderClosure
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma normalizedRadius.sum {ι : Type*} (s : Finset ι) {x y : ι → PowerSeries P} (h : ∀ i ∈ s, normalizedRadius (x i) (y i)) :
    normalizedRadius (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rel_refl (0 : PowerSeries P)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma sum_isIntegral {ι : Type*} (s : Finset ι) {F : ι → series j P} (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (F i)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isIntegral_C (j := j) (a := (0 : P)) (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntegral_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma homogeneousComponent_isIntegral {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (henselPoint m f) := coeff_pow_norm_le zero_le_one hf

noncomputable def valuationOrder (w : Fin j → series j P) (U : Fin j → PowerSeries P) (q : ℕ) (c : ℝ) (f : series j P) :
    ℕ∞ := polynomialOrder (psi w U q c f)

section
variable {w : Fin j → series j P} {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ}
variable {p : ℕ} [Fact p.Prime] [CharP P p] {k : ℕ} (hq : IsQuotient p w)
  (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
  (hU : ∀ m, IsIntegralPolynomial (U m)) (hr : radius w q c) (hc : c < 1) (hqk : q = p ^ k)
include hq hU0 hU hr hc hqk

lemma exponent_pos : 1 ≤ q := by
  rw [hqk]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos

lemma psi_sum {ι : Type*} (s : Finset ι) {F : ι → series j P} (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (F i)) :
    normalizedRadius (psi w U q c (∑ i ∈ s, F i)) (∑ i ∈ s, psi w U q c (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psi_zero hq hU0 hU hr hc (exponent_pos hq hU0 hU hr hc hqk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (F i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (psi_add hq hU0 hU hr hc hqk h1 (sum_isIntegral s h2)).trans ((rel_refl _).add (ih h2))

lemma psi_decomposition {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) :
    normalizedRadius (psi w U q c f) (psi w U q c (C (constantCoeff f)) + ∑ m, psi w U q c (X m) * psi w U q c (henselPoint m f)) := by
  have hf0 : ‖constantCoeff f‖ ≤ 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0
  have hterm : ∀ m ∈ Finset.univ, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m * henselPoint m f) := fun m _ => isIntegral_mul (isIntegral_X m) (homogeneousComponent_isIntegral hf m)
  have e := exists_decomposition f
  conv_lhs => rw [e]
  refine (psi_add hq hU0 hU hr hc hqk (isIntegral_C hf0) (sum_isIntegral _ hterm)).trans ((rel_refl _).add ?_)
  refine (psi_sum hq hU0 hU hr hc hqk _ hterm).trans (normalizedRadius.sum _ fun m _ => ?_)
  exact changeOfVariables_mul hq hU0 hU hr (isIntegral_X m) (homogeneousComponent_isIntegral hf m) hc

theorem order_mul_eq_add {f h : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral h) :
    valuationOrder w U q c (f * h) = valuationOrder w U q c f + valuationOrder w U q c h := by
  unfold valuationOrder
  rw [order_congr (changeOfVariables_mul hq hU0 hU hr hf hh hc), order_mul (isIntegral_changeOfVariables hq hU0 hU hr hf) (isIntegral_changeOfVariables hq hU0 hU hr hh)]

theorem order_add_ge_min {f h : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral h) :
    min (valuationOrder w U q c f) (valuationOrder w U q c h) ≤ valuationOrder w U q c (f + h) := by
  unfold valuationOrder
  rw [order_congr (psi_add hq hU0 hU hr hc hqk hf hh)]
  exact order_add _ _

theorem order_zero {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : valuationOrder w U q c f = 0 ↔ ‖constantCoeff f‖ = 1 := by
  unfold valuationOrder
  rw [order_eq_zero, psi_const hq hU0 hU hr hc (exponent_pos hq hU0 hU hr hc hqk) hf]

theorem order_top {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hs : ∀ I, ‖coeff I f‖ < 1) : valuationOrder w U q c f = ⊤ := by
  have hq1 := exponent_pos hq hU0 hU hr hc hqk
  have key : ∀ M, ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → (∀ I, ‖coeff I f‖ < 1) → HasSmallLowOrderCoeffs M (psi w U q c f) := by
    intro M
    induction M with
    | zero => intro f _ _ n hn; omega
    | succ M ih =>
      intro f hf hs
      refine HasSmallLowOrderCoeffs.of_norm ?_ (psi_decomposition hq hU0 hU hr hc hqk hf)
      have hf0 : ‖constantCoeff f‖ < 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hs 0
      refine HasSmallLowOrderCoeffs.add ?_ (HasSmallLowOrderCoeffs.sum _ fun m _ => ?_)
      · refine HasSmallLowOrderCoeffs.of_norm (fun n _ => ?_) (psi_C hq hU0 hU hr hc hq1 hf0.le)
        change ‖PowerSeries.coeff n (PowerSeries.C (constantCoeff f ^ q))‖ < 1
        rw [PowerSeries.coeff_C]; split_ifs
        · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hf0 (by omega)
        · simp
      · have hX := isIntegral_X (P := P) m
        have hc0 : ‖PowerSeries.constantCoeff (psi w U q c (X m))‖ < 1 := by
          by_contra hge; push Not at hge
          have := (psi_const hq hU0 hU hr hc hq1 hX).1 hge
          rw [constantCoeff_X, norm_zero] at this; exact zero_ne_one this
        exact isSmallLowOrder_mul (isIntegral_changeOfVariables hq hU0 hU hr hX) hc0 (isIntegral_changeOfVariables hq hU0 hU hr (homogeneousComponent_isIntegral hf m))
          (ih _ (homogeneousComponent_isIntegral hf m) (coeff_pow_norm_lt hs))
  exact isSmallLowOrder_top fun M => key M f hf hs

theorem order_X (hUn : ∃ m n, ‖PowerSeries.coeff n (U m)‖ = 1) : ∃ m, valuationOrder w U q c (X m) ≠ ⊤ := by
  have hq1 := exponent_pos hq hU0 hU hr hc hqk
  by_contra hall; push Not at hall
  have hX0 : ∀ m, normalizedRadius (psi w U q c (X m)) 0 := fun m => rel_zero_iff.2 (hall m)
  obtain ⟨l, n, hn⟩ := hUn
  have hw := hasWeight_of hq
  have hwl := (hw l).1
  have h1 : normalizedRadius (psi w U q c (w l)) 0 := by
    refine (psi_decomposition hq hU0 hU hr hc hqk hwl).trans ?_
    have e0 : constantCoeff (w l) = 0 := (hw l).2
    rw [e0]
    have a1 := psi_C hq hU0 hU hr hc hq1 (j := j) (a := (0 : P)) (by simp)
    rw [zero_pow (by omega), map_zero] at a1
    have a2 : normalizedRadius (∑ m, psi w U q c (X m) * psi w U q c (henselPoint m (w l))) 0 := by
      have := normalizedRadius.sum Finset.univ (fun m _ => rel_zero_mul (hX0 m) (isIntegral_changeOfVariables hq hU0 hU hr (homogeneousComponent_isIntegral hwl m)))
      simpa using this
    simpa using a1.add a2
  have hsw : subst w (X l : series j P) = w l := subst_X (hasSubst_C fun m => (hw m).2) l
  have h2 := psi_subst hq hU0 hU hr hc hq1 (isIntegral_X (P := P) l)
  rw [hsw, subst_X (hasSubst_C hU0)] at h2
  have h3 : normalizedRadius ((U l) ^ q) 0 := h2.symm.trans h1
  have h4 := rel_zero_iff.1 h3
  rw [order_pow (hU l)] at h4
  have h5 : polynomialOrder (U l) = ⊤ := by
    by_contra hne
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← ha] at h4
    exact ENat.coe_ne_top _ (by rw [← h4]; push_cast; rfl)
  exact absurd hn (ne_of_lt (order_eq_top.1 h5 n))

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
