import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def unitIntervalSet (τ : Fin j → series j P) : Prop := ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m) ∧ ‖constantCoeff (τ m)‖ < 1

lemma unitIntervalSet.isBounded {τ : Fin j → series j P} (h : unitIntervalSet τ) (m : Fin j) : IsBounded (τ m) := ⟨1, (h m).1⟩

lemma unitIntegral_of_isAutomorphism {τ : Fin j → series j P} (h : IsAutomorphism τ) : unitIntervalSet τ := h.1

lemma unitIntegral_X : unitIntervalSet (fun m => (X m : series j P)) := fun m =>
  ⟨fun I => by
    rw [coeff_X]; split_ifs <;> simp, by simp⟩

lemma norm_sub_le (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

variable [CompleteSpace P]

lemma exists_admissible {τ : Fin j → series j P} (h : unitIntervalSet τ) {a : Fin j → P} (ha : IsInDomain a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissible ρ τ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  obtain ⟨ρ, h0, h1, h2, h3⟩ := exists_radius_of_large (a := fun m => constantCoeff (τ m)) (b := a)
    (fun m => (h m).2) ha
  exact ⟨ρ, h0, h1, fun m => ⟨(h m).1, h2 m⟩, h3⟩

lemma monomial_eval_zero (I : Fin j →₀ ℕ) (hI : I ≠ 0) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : Fin j → P) I = 0 := by
  classical
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  apply Finset.prod_eq_zero (i := m) (Finsupp.mem_support_iff.2 (by simpa using hm))
  simp only [Pi.zero_apply]
  exact zero_pow (by simpa using hm)

lemma evalAt_zero (f : series j P) : evalAt (0 : Fin j → P) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0 (fun I hI => by rw [monomial_eval_zero I hI, mul_zero])]
  simp [monomial_zero, coeff_zero_eq_constantCoeff_apply]

lemma evalAt_comp {τ : Fin j → series j P} (hτ : unitIntervalSet τ) {a : Fin j → P} (ha : IsInDomain a)
    {f : series j P} (hf : IsBounded f) :
    evalAt a (comparison τ f) = evalAt (fun m => evalAt a (τ m)) f := by
  obtain ⟨ρ, h0, h1, hA, hρ⟩ := exists_admissible hτ ha
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.evalAt_comp hA h0 h1 hρ hf

lemma eval_mem_domain {τ : Fin j → series j P} (hτ : unitIntervalSet τ) {a : Fin j → P} (ha : IsInDomain a) :
    IsInDomain fun m => evalAt a (τ m) := by
  obtain ⟨ρ, h0, h1, hA, hρ⟩ := exists_admissible hτ ha
  exact fun m => (norm_evalAt_le hA h0 h1.le hρ m).trans_lt h1

lemma constantCoeff_comp {τ : Fin j → series j P} (hτ : unitIntervalSet τ) {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← evalAt_zero, evalAt_comp hτ (fun m => by simp) hf]
  simp only [evalAt_zero]

lemma lipschitzWith {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) {a b : Fin j → P} (ha : IsInDomain a) (hb : IsInDomain b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hab : ∀ m, ‖b m - a m‖ ≤ r) :
    ‖evalAt b f - evalAt a f‖ ≤ r := by
  have hfb : IsBounded f := ⟨1, hf⟩
  set d : Fin j → P := fun m => b m - a m with hd
  have hdD : IsInDomain d := fun m => (norm_sub_le (b m) (a m)).trans_lt (max_lt (hb m) (ha m))
  set g := comparison (recenter a) f with hg
  have hgB : IsBounded g := isBounded_recenter ha hfb
  have hgI : ∀ I, ‖coeff I g‖ ≤ 1 := fun I =>
    (norm_coeff_le_supNorm hgB I).trans ((supNorm_recenter ha hfb).trans_le (supNorm_le zero_le_one hf))
  have e1 : evalAt b f = evalAt d g := by
    rw [hg, evalAt_recenter ha hdD hfb]; congr 1; funext m; simp [hd]
  have e2 : evalAt a f = constantCoeff g := by
    rw [← evalAt_zero, hg, evalAt_recenter ha (fun m => by simp) hfb]; simp
  rw [e1, e2, ← eval_C d (constantCoeff g), ← eval_sub hdD hgB (hasBoundedCoeffs_C _)]
  apply norm_tsum_le_of_le hr0
  intro I
  rw [norm_mul]
  by_cases hI : I = 0
  · subst hI; simp [coeff_zero_eq_constantCoeff_apply]; exact hr0
  · rw [map_sub, coeff_C, if_neg hI, sub_zero]
    have hm := norm_monomial_le hr0 hab I
    have hdeg : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]; intro h0; exact hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    calc ‖coeff I g‖ * ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial d I‖ ≤ 1 * r ^ I.degree :=
          mul_le_mul (hgI I) hm (norm_nonneg _) zero_le_one
      _ ≤ r := by rw [one_mul]; exact pow_le_of_le_one hr0 hr1 (by omega)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
