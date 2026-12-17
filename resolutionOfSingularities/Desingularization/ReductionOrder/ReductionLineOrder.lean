import Desingularization.ReductionOrder.LowCoeffsNormLtOne
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma IsCloseCoeffwise.sum {ι : Type*} (s : Finset ι) {x y : ι → PowerSeries P} (h : ∀ i ∈ s, IsCloseCoeffwise (x i) (y i)) :
    IsCloseCoeffwise (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCloseCoeffwise_refl (0 : PowerSeries P)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasIntegralCoeffs_sum {ι : Type*} (s : Finset ι) {F : ι → PolydiscSeries j P} (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasIntegralCoeffs_C (j := j) (a := (0 : P)) (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasIntegralCoeffs_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasIntegralCoeffs_divXOfFirstVar {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (divXOfFirstVar m f) := norm_coeff_divXOfFirstVar_le zero_le_one hf

noncomputable def reductionLineOrder (w : Fin j → PolydiscSeries j P) (U : Fin j → PowerSeries P) (q : ℕ) (c : ℝ) (f : PolydiscSeries j P) :
    ℕ∞ := reductionOrder (lineRestriction w U q c f)

section
variable {w : Fin j → PolydiscSeries j P} {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ}
variable {p : ℕ} [Fact p.Prime] [CharP P p] {k : ℕ} (hq : IsQuotientPolydisc p w)
  (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
  (hU : ∀ m, HasIntegralCoeffs (U m)) (hr : PowApproxByPullback w q c) (hc : c < 1) (hqk : q = p ^ k)
include hq hU0 hU hr hc hqk

lemma one_le_q : 1 ≤ q := by
  rw [hqk]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos

lemma lineRestriction_sum {ι : Type*} (s : Finset ι) {F : ι → PolydiscSeries j P} (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F i)) :
    IsCloseCoeffwise (lineRestriction w U q c (∑ i ∈ s, F i)) (∑ i ∈ s, lineRestriction w U q c (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lineRestriction_zero hq hU0 hU hr hc (one_le_q hq hU0 hU hr hc hqk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (lineRestriction_add hq hU0 hU hr hc hqk h1 (hasIntegralCoeffs_sum s h2)).trans ((isCloseCoeffwise_refl _).add (ih h2))

lemma lineRestriction_decomp {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    IsCloseCoeffwise (lineRestriction w U q c f) (lineRestriction w U q c (C (constantCoeff f)) + ∑ m, lineRestriction w U q c (X m) * lineRestriction w U q c (divXOfFirstVar m f)) := by
  have hf0 : ‖constantCoeff f‖ ≤ 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0
  have hterm : ∀ m ∈ Finset.univ, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m * divXOfFirstVar m f) := fun m _ => hasIntegralCoeffs_mul (hasIntegralCoeffs_X m) (hasIntegralCoeffs_divXOfFirstVar hf m)
  have e := eq_C_add_sum_X_mul_divXOfFirstVar f
  conv_lhs => rw [e]
  refine (lineRestriction_add hq hU0 hU hr hc hqk (hasIntegralCoeffs_C hf0) (hasIntegralCoeffs_sum _ hterm)).trans ((isCloseCoeffwise_refl _).add ?_)
  refine (lineRestriction_sum hq hU0 hU hr hc hqk _ hterm).trans (IsCloseCoeffwise.sum _ fun m _ => ?_)
  exact isCloseCoeffwise_lineRestriction_mul hq hU0 hU hr (hasIntegralCoeffs_X m) (hasIntegralCoeffs_divXOfFirstVar hf m) hc

theorem reductionLineOrder_mul {f h : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) :
    reductionLineOrder w U q c (f * h) = reductionLineOrder w U q c f + reductionLineOrder w U q c h := by
  unfold reductionLineOrder
  rw [reductionOrder_eq_of_isCloseCoeffwise (isCloseCoeffwise_lineRestriction_mul hq hU0 hU hr hf hh hc), reductionOrder_mul (hasIntegralCoeffs_lineRestriction hq hU0 hU hr hf) (hasIntegralCoeffs_lineRestriction hq hU0 hU hr hh)]

theorem min_reductionLineOrder_le_add {f h : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) :
    min (reductionLineOrder w U q c f) (reductionLineOrder w U q c h) ≤ reductionLineOrder w U q c (f + h) := by
  unfold reductionLineOrder
  rw [reductionOrder_eq_of_isCloseCoeffwise (lineRestriction_add hq hU0 hU hr hc hqk hf hh)]
  exact reductionOrder_add _ _

theorem reductionLineOrder_eq_zero_iff {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : reductionLineOrder w U q c f = 0 ↔ ‖constantCoeff f‖ = 1 := by
  unfold reductionLineOrder
  rw [reductionOrder_eq_zero_iff, one_le_norm_constantCoeff_lineRestriction_iff hq hU0 hU hr hc (one_le_q hq hU0 hU hr hc hqk) hf]

theorem reductionLineOrder_eq_top_of_forall_norm_coeff_lt_one {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hs : ∀ I, ‖coeff I f‖ < 1) : reductionLineOrder w U q c f = ⊤ := by
  have hq1 := one_le_q hq hU0 hU hr hc hqk
  have key : ∀ M, ∀ f : PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → (∀ I, ‖coeff I f‖ < 1) → LowCoeffsNormLtOne M (lineRestriction w U q c f) := by
    intro M
    induction M with
    | zero => intro f _ _ n hn; omega
    | succ M ih =>
      intro f hf hs
      refine LowCoeffsNormLtOne.of_isCloseCoeffwise ?_ (lineRestriction_decomp hq hU0 hU hr hc hqk hf)
      have hf0 : ‖constantCoeff f‖ < 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hs 0
      refine LowCoeffsNormLtOne.add ?_ (LowCoeffsNormLtOne.sum _ fun m _ => ?_)
      · refine LowCoeffsNormLtOne.of_isCloseCoeffwise (fun n _ => ?_) (lineRestriction_C hq hU0 hU hr hc hq1 hf0.le)
        change ‖PowerSeries.coeff n (PowerSeries.C (constantCoeff f ^ q))‖ < 1
        rw [PowerSeries.coeff_C]; split_ifs
        · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hf0 (by omega)
        · simp
      · have hX := hasIntegralCoeffs_X (P := P) m
        have hc0 : ‖PowerSeries.constantCoeff (lineRestriction w U q c (X m))‖ < 1 := by
          by_contra hge; push Not at hge
          have := (one_le_norm_constantCoeff_lineRestriction_iff hq hU0 hU hr hc hq1 hX).1 hge
          rw [constantCoeff_X, norm_zero] at this; exact zero_ne_one this
        exact lowCoeffsNormLtOne_mul (hasIntegralCoeffs_lineRestriction hq hU0 hU hr hX) hc0 (hasIntegralCoeffs_lineRestriction hq hU0 hU hr (hasIntegralCoeffs_divXOfFirstVar hf m))
          (ih _ (hasIntegralCoeffs_divXOfFirstVar hf m) (norm_coeff_divXOfFirstVar_lt_one hs))
  exact reductionOrder_eq_top_of_forall_lowCoeffsNormLtOne fun M => key M f hf hs

theorem exists_reductionLineOrder_X_ne_top (hUn : ∃ m n, ‖PowerSeries.coeff n (U m)‖ = 1) : ∃ m, reductionLineOrder w U q c (X m) ≠ ⊤ := by
  have hq1 := one_le_q hq hU0 hU hr hc hqk
  by_contra hall; push Not at hall
  have hX0 : ∀ m, IsCloseCoeffwise (lineRestriction w U q c (X m)) 0 := fun m => isCloseCoeffwise_zero_iff.2 (hall m)
  obtain ⟨l, n, hn⟩ := hUn
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  have hwl := (hw l).1
  have h1 : IsCloseCoeffwise (lineRestriction w U q c (w l)) 0 := by
    refine (lineRestriction_decomp hq hU0 hU hr hc hqk hwl).trans ?_
    have e0 : constantCoeff (w l) = 0 := (hw l).2
    rw [e0]
    have a1 := lineRestriction_C hq hU0 hU hr hc hq1 (j := j) (a := (0 : P)) (by simp)
    rw [zero_pow (by omega), map_zero] at a1
    have a2 : IsCloseCoeffwise (∑ m, lineRestriction w U q c (X m) * lineRestriction w U q c (divXOfFirstVar m (w l))) 0 := by
      have := IsCloseCoeffwise.sum Finset.univ (fun m _ => isCloseCoeffwise_zero_mul_of_hasIntegralCoeffs (hX0 m) (hasIntegralCoeffs_lineRestriction hq hU0 hU hr (hasIntegralCoeffs_divXOfFirstVar hwl m)))
      simpa using this
    simpa using a1.add a2
  have hsw : subst w (X l : PolydiscSeries j P) = w l := subst_X (hasSubst_of_constantCoeff_eq_zero fun m => (hw m).2) l
  have h2 := lineRestriction_subst hq hU0 hU hr hc hq1 (hasIntegralCoeffs_X (P := P) l)
  rw [hsw, subst_X (hasSubst_of_constantCoeff_eq_zero hU0)] at h2
  have h3 : IsCloseCoeffwise ((U l) ^ q) 0 := h2.symm.trans h1
  have h4 := isCloseCoeffwise_zero_iff.1 h3
  rw [reductionOrder_pow (hU l)] at h4
  have h5 : reductionOrder (U l) = ⊤ := by
    by_contra hne
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← ha] at h4
    exact ENat.coe_ne_top _ (by rw [← h4]; push_cast; rfl)
  exact absurd hn (ne_of_lt (reductionOrder_eq_top_iff.1 h5 n))

end

end Desingularization.NilpotentDerivations.OrderIdeals
