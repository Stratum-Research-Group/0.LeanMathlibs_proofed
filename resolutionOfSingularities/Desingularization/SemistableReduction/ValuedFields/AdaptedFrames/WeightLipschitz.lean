import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ArbitraryBaseChange
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma weight_pow_sub_le {u w : P} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (e : ℕ) : ‖u ^ e - w ^ e‖ ≤ ‖u - w‖ := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : u ^ (e + 1) - w ^ (e + 1) = u ^ e * (u - w) + (u ^ e - w ^ e) * w := by ring
    rw [h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans ih

lemma weight_mul_sub_le {a a' b b' : P} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) :
    ‖a * b - a' * b'‖ ≤ max ‖a - a'‖ ‖b - b'‖ := by
  have h1 : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [h1, max_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hb'

lemma weight_monomial_sub_le {x y : Fin j → P} (hx : ∀ m, ‖x m‖ ≤ 1) (hy : ∀ m, ‖y m‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖SeriesComposition.monomial x I - SeriesComposition.monomial y I‖ ≤ ‖x - y‖ := by
  classical
  induction I using Finsupp.induction with
  | zero => simp [SeriesComposition.monomial_zero]
  | single_add a b f ha hb ih =>
    rw [SeriesComposition.monomial_add, SeriesComposition.monomial_add, SeriesComposition.monomial_single, SeriesComposition.monomial_single]
    have hy1 : ‖SeriesComposition.monomial y f‖ ≤ 1 := by
      have := SeriesComposition.norm_monomial_le zero_le_one hy f
      rwa [one_pow] at this
    refine (weight_mul_sub_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)) hy1).trans
      (max_le ?_ ih)
    refine (weight_pow_sub_le (hx a) (hy a) b).trans ?_
    have := norm_le_pi_norm (x - y) a
    simpa using this

theorem lipschitz {τ : Fin j → series j P} (hτ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m)) {x y : Fin j → P} (hx : IsInDomain x) (hy : IsInDomain y) :
    ‖(fun m => evalAt x (τ m)) - fun m => evalAt y (τ m)‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => ?_
  simp only [Pi.sub_apply]
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum,
    ← (SeriesComposition.summable_eval hx (hτ m).isBounded).tsum_sub (SeriesComposition.summable_eval hy (hτ m).isBounded)]
  apply SeriesComposition.norm_tsum_le_of_le (norm_nonneg _)
  intro I
  rw [← mul_sub, norm_mul]
  calc ‖coeff I (τ m)‖ * ‖SeriesComposition.monomial x I - SeriesComposition.monomial y I‖ ≤ 1 * ‖x - y‖ :=
        mul_le_mul (hτ m I) (weight_monomial_sub_le (fun m => (hx m).le) (fun m => (hy m).le) I)
          (norm_nonneg _) zero_le_one
    _ = ‖x - y‖ := one_mul _

theorem displacement_apply_point {D : Fin j → series j P} (hD : IsAutomorphism D) {w : Fin j → P} (hw : IsInDomain w) :
    ‖(fun m => evalAt w (D m)) - w‖ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm D := by
  have h0 : 0 ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm D := Real.iSup_nonneg fun m => SeriesComposition.supNorm_nonneg _
  refine (pi_norm_le_iff_of_nonneg h0).2 fun m => ?_
  simp only [Pi.sub_apply]
  have hb : IsBounded (D m - X m) := SeriesComposition.hasBoundedCoeffs_sub (hD.1 m).1.isBounded (SeriesComposition.hasBoundedCoeffs_X m)
  have e : evalAt w (D m) - w m = evalAt w (D m - X m) := by
    rw [SeriesComposition.eval_sub hw (hD.1 m).1.isBounded (SeriesComposition.hasBoundedCoeffs_X m), SeriesComposition.eval_X]
  rw [e]
  refine (SeriesComposition.norm_eval_le (fun m => (hw m).le) _ hb).trans ?_
  unfold Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm
  exact le_ciSup (f := fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (D m - X m)) (Set.finite_range _).bddAbove m

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
