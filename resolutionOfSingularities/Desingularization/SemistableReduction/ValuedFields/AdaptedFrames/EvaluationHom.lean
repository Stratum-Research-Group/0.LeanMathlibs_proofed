import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedCoefficients
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

def basePoint (_hj : j ≤ n) (a : Fin j → P) : Fin n → P := fun i => if h : (i : ℕ) < j then a ⟨i, h⟩ else 0

lemma point_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) : basePoint hj a (Fin.castLE hj m) = a m := by
  simp [basePoint, m.2]

lemma norm_point_le (hj : j ≤ n) {a : Fin j → P} {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ m, ‖a m‖ ≤ ρ) (i : Fin n) :
    ‖basePoint hj a i‖ ≤ ρ := by
  unfold basePoint
  split_ifs
  · exact ha _
  · simpa using hρ

lemma monotone_map (hj : j ≤ n) (A : Fin n → P) (d : Fin j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial A (Finsupp.mapDomain (Fin.castLE hj) d) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => A (Fin.castLE hj m)) d := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma evalAt_lift (hj : j ≤ n) (A : Fin n → P) (f : series j P) :
    evalAt A (chartLift hj f) = evalAt (fun m => A (Fin.castLE hj m)) f := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_eq_tsum, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_eq_tsum, ← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq]
  · congr 1
    funext d
    rw [coeff_embed_map, monotone_map]
  · intro I hI
    rw [Function.mem_support] at hI
    by_cases hr : IsInRange j I
    · exact ⟨residue hj I, map_restrict hj hr⟩
    · exfalso
      apply hI
      rw [coeff_embed, if_neg hr, zero_mul]

lemma evalAt_zero_eq_constantCoeff {σ : Type} (f : MvPowerSeries σ P) : evalAt (0 : σ → P) f = constantCoeff f := by
  classical
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_eq_tsum, tsum_eq_single 0]
  · simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : σ → P) I = 0 := by
      unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

variable [CompleteSpace P] {σ : Type} [LinearOrder σ] [Finite σ]

lemma norm_evalAt_sub_const_le {A : σ → P} {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA : ∀ m, ‖A m‖ ≤ ρ)
    (hC : 0 ≤ C) {f : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ C) :
    ‖evalAt A f - constantCoeff f‖ ≤ ρ * C := by
  classical
  have hs := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.summable_eval (fun m => (hA m).trans_lt hρ1) (⟨C, hf⟩ : IsBounded f)
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_eq_tsum, hs.tsum_eq_add_tsum_ite 0, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial_zero, mul_one, coeff_zero_eq_constantCoeff_apply,
    add_sub_cancel_left]
  refine Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.norm_tsum_le_of_le (mul_nonneg hρ0 hC) fun I => ?_
  split_ifs with hI
  · simpa using mul_nonneg hρ0 hC
  · rw [norm_mul, mul_comm ρ C]
    refine mul_le_mul (hf I) ((Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.norm_monomial_le hρ0 hA I).trans ?_) (norm_nonneg _) hC
    have hd : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h
      exact hI ((Finsupp.degree_eq_zero_iff I).1 h)
    simpa using pow_le_pow_of_le_one hρ0 hρ1.le hd

noncomputable def evalHom {R : Type*} [Ring R] (T : R →+* MvPowerSeries σ P) (hT : ∀ x, IsBounded (T x))
    (A : σ → P) (hA : ∀ m, ‖A m‖ < 1) : R →+* P where
  toFun x := evalAt A (T x)
  map_one' := by rw [map_one, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_one]
  map_mul' x y := by rw [map_mul, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_mul hA (hT x) (hT y)]
  map_zero' := by rw [map_zero, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_zero]
  map_add' x y := by rw [map_add, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_add hA (hT x) (hT y)]

lemma evalHom_apply {R : Type*} [Ring R] (T : R →+* MvPowerSeries σ P) (hT : ∀ x, IsBounded (T x))
    (A : σ → P) (hA : ∀ m, ‖A m‖ < 1) (x : R) : evalHom T hT A hA x = evalAt A (T x) := rfl

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
