import Desingularization.SemistableReduction.LevelSubgroups.DeckBaseChangeCriterion
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma norm_pow_sub_pow_le {u w : P} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (e : ℕ) : ‖u ^ e - w ^ e‖ ≤ ‖u - w‖ := by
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

lemma norm_mul_sub_mul_le_max {a a' b b' : P} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) :
    ‖a * b - a' * b'‖ ≤ max ‖a - a'‖ ‖b - b'‖ := by
  have h1 : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [h1, max_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hb'

lemma norm_mono_sub_mono_le {x y : Fin j → P} (hx : ∀ m, ‖x m‖ ≤ 1) (hy : ∀ m, ‖y m‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ ‖x - y‖ := by
  classical
  induction I using Finsupp.induction with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  | single_add a b f ha hb ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]
    have hy1 : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y f‖ ≤ 1 := by
      have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hy f
      rwa [one_pow] at this
    refine (norm_mul_sub_mul_le_max (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)) hy1).trans
      (max_le ?_ ih)
    refine (norm_pow_sub_pow_le (hx a) (hy a) b).trans ?_
    have := norm_le_pi_norm (x - y) a
    simpa using this

theorem norm_evalAt_sub_evalAt_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) {x y : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    ‖(fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m)) - fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (τ m)‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => ?_
  simp only [Pi.sub_apply]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq,
    ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hx (hτ m).hasBoundedCoeffs).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hy (hτ m).hasBoundedCoeffs)]
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (norm_nonneg _)
  intro I
  rw [← mul_sub, norm_mul]
  calc ‖coeff I (τ m)‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ 1 * ‖x - y‖ :=
        mul_le_mul (hτ m I) (norm_mono_sub_mono_le (fun m => (hx m).le) (fun m => (hy m).le) I)
          (norm_nonneg _) zero_le_one
    _ = ‖x - y‖ := one_mul _

theorem norm_evalAt_sub_le_displacementNorm {D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hD : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D) {w : Fin j → P} (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w) :
    ‖(fun m => Desingularization.NonarchimedeanAnalysis.evalTsum w (D m)) - w‖ ≤ displacementNorm D := by
  have h0 : 0 ≤ displacementNorm D := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  refine (pi_norm_le_iff_of_nonneg h0).2 fun m => ?_
  simp only [Pi.sub_apply]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hD.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum w (D m) - w m = Desingularization.NonarchimedeanAnalysis.evalTsum w (D m - X m) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hw (hD.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  rw [e]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hw m).le) _ hb).trans ?_
  unfold displacementNorm
  exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m)) (Set.finite_range _).bddAbove m

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
