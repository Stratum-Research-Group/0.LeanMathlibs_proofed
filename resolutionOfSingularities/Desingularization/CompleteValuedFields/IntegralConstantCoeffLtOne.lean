import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscRecentering
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralConstantCoeffLtOne (τ : Fin j → PolydiscSeries j P) : Prop := ∀ m, HasIntegralCoeffs (τ m) ∧ ‖constantCoeff (τ m)‖ < 1

lemma IsIntegralConstantCoeffLtOne.hasBoundedCoeffs {τ : Fin j → PolydiscSeries j P} (h : IsIntegralConstantCoeffLtOne τ) (m : Fin j) : HasBoundedCoeffs (τ m) := ⟨1, (h m).1⟩

lemma isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism {τ : Fin j → PolydiscSeries j P} (h : IsPolydiscAutomorphism τ) : IsIntegralConstantCoeffLtOne τ := h.1

lemma isIntegralConstantCoeffLtOne_X : IsIntegralConstantCoeffLtOne (fun m => (X m : PolydiscSeries j P)) := fun m =>
  ⟨fun I => by
    rw [coeff_X]; split_ifs <;> simp, by simp⟩

lemma norm_sub_le_max (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

variable [CompleteSpace P]

lemma exists_isAdmissibleSubst_radius_lt_one {τ : Fin j → PolydiscSeries j P} (h : IsIntegralConstantCoeffLtOne τ) {a : Fin j → P} (ha : InOpenUnitPolydisc a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissibleSubst ρ τ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  obtain ⟨ρ, h0, h1, h2, h3⟩ := exists_lt_one_norm_le_of_two_inOpenUnitPolydisc (a := fun m => constantCoeff (τ m)) (b := a)
    (fun m => (h m).2) ha
  exact ⟨ρ, h0, h1, fun m => ⟨(h m).1, h2 m⟩, h3⟩

lemma monomialEval_zero (I : Fin j →₀ ℕ) (hI : I ≠ 0) : monomialEval (0 : Fin j → P) I = 0 := by
  classical
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [monomialEval, Finsupp.prod]
  apply Finset.prod_eq_zero (i := m) (Finsupp.mem_support_iff.2 (by simpa using hm))
  simp only [Pi.zero_apply]
  exact zero_pow (by simpa using hm)

lemma evalTsum_zero (f : PolydiscSeries j P) : evalTsum (0 : Fin j → P) f = constantCoeff f := by
  rw [evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero I hI, mul_zero])]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, coeff_zero_eq_constantCoeff_apply]

lemma evalTsum_comp {τ : Fin j → PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {a : Fin j → P} (ha : InOpenUnitPolydisc a)
    {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    evalTsum a (comp τ f) = evalTsum (fun m => evalTsum a (τ m)) f := by
  obtain ⟨ρ, h0, h1, hA, hρ⟩ := exists_isAdmissibleSubst_radius_lt_one hτ ha
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA h0 h1 hρ hf

lemma inOpenUnitPolydisc_evalTsum {τ : Fin j → PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {a : Fin j → P} (ha : InOpenUnitPolydisc a) :
    InOpenUnitPolydisc fun m => evalTsum a (τ m) := by
  obtain ⟨ρ, h0, h1, hA, hρ⟩ := exists_isAdmissibleSubst_radius_lt_one hτ ha
  exact fun m => (norm_evalTsum_apply_le hA h0 h1.le hρ m).trans_lt h1

lemma constantCoeff_comp {τ : Fin j → PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    constantCoeff (comp τ f) = evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalTsum_zero, evalTsum_comp hτ (fun m => by simp) hf]
  simp only [evalTsum_zero]

lemma norm_evalTsum_sub_le_of_hasIntegralCoeffs {f : PolydiscSeries j P} (hf : HasIntegralCoeffs f) {a b : Fin j → P} (ha : InOpenUnitPolydisc a) (hb : InOpenUnitPolydisc b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hab : ∀ m, ‖b m - a m‖ ≤ r) :
    ‖evalTsum b f - evalTsum a f‖ ≤ r := by
  have hfb : HasBoundedCoeffs f := ⟨1, hf⟩
  set d : Fin j → P := fun m => b m - a m with hd
  have hdD : InOpenUnitPolydisc d := fun m => (norm_sub_le_max (b m) (a m)).trans_lt (max_lt (hb m) (ha m))
  set g := comp (translateSubst a) f with hg
  have hgB : HasBoundedCoeffs g := hasBoundedCoeffs_comp_translateSubst ha hfb
  have hgI : ∀ I, ‖coeff I g‖ ≤ 1 := fun I =>
    (norm_coeff_le_supNorm hgB I).trans ((supNorm_comp_translateSubst ha hfb).trans_le (supNorm_le zero_le_one hf))
  have e1 : evalTsum b f = evalTsum d g := by
    rw [hg, evalTsum_comp_translateSubst ha hdD hfb]; congr 1; funext m; simp [hd]
  have e2 : evalTsum a f = constantCoeff g := by
    rw [← evalTsum_zero, hg, evalTsum_comp_translateSubst ha (fun m => by simp) hfb]; simp
  rw [e1, e2, ← evalTsum_C d (constantCoeff g), ← evalTsum_sub hdD hgB (hasBoundedCoeffs_C _)]
  apply norm_tsum_le_of_forall_norm_le hr0
  intro I
  rw [norm_mul]
  by_cases hI : I = 0
  · subst hI; simp [coeff_zero_eq_constantCoeff_apply]; exact hr0
  · rw [map_sub, coeff_C, if_neg hI, sub_zero]
    have hm := norm_monomialEval_le_pow_degree hr0 hab I
    have hdeg : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]; intro h0; exact hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    calc ‖coeff I g‖ * ‖monomialEval d I‖ ≤ 1 * r ^ I.degree :=
          mul_le_mul (hgI I) hm (norm_nonneg _) zero_le_one
      _ ≤ r := by rw [one_mul]; exact pow_le_of_le_one hr0 hr1 (by omega)

end
end Desingularization.NonarchimedeanAnalysis.PolydiscRecentering
