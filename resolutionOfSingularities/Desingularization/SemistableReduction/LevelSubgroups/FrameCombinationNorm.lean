import Desingularization.SemistableReduction.LevelSubgroups.BaseChangeOfModels
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : PowerSeriesModel p ι t j} {hj : j ≤ n}

lemma fiberNorm_frameCombination_eq_supNorm {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r r' : ℕ} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (hA : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l)) (c : Fin r' → P) (h : Fin r → S.M) :
    fiberCombinationSupNorm S hj x (fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum x (A a l)) h =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, c a • restrictFiberAt hj x (extendedCombination S hj (A a) h)) := by
  have e : (fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum x (A a l)) = fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (frameTuple (fun a => C (c a)) A l) := by
    funext l
    rw [show frameTuple (fun a => C (c a)) A l = ∑ a, C (c a) * A a l from rfl, eval_sum_of_isBounded hx _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hA a l)]
    exact Finset.sum_congr rfl fun a _ => by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hA a l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e, fiberNorm_eval_eq_supNorm_fiberAt hx (isBounded_frameTuple (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) hA)]
  congr 1
  have e2 := extendedCombination_linearCombination (S := S) (hj := hj) (fun a => C (c a)) (fun a l => A a l) h
  rw [show frameTuple (fun a => C (c a)) A = fun l => ∑ a, C (c a) * A a l from rfl]
  refine (congrArg (restrictFiberAt hj x) e2).trans ?_
  rw [fiberAt_sum_extendVars_mul_eq_sum_smul hj hx _ _ (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) fun a => isBounded_extendedCombination (fun l => hA a l) h]
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma norm_evalAt_sub_constantCoeff_le {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) {x : Fin j → P} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hx : ∀ m, ‖x m‖ ≤ ρ) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g - constantCoeff g‖ ≤ ρ := by
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => (hx m).trans_lt h1
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C x (constantCoeff g), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hxD hg.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)]
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le h0
  intro I
  by_cases hI : I = 0
  · subst hI; simpa using h0
  · rw [norm_mul]
    have hdeg : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]; intro hd; exact hI ((Finsupp.degree_eq_zero_iff I).1 hd)
    have hcI : ‖coeff I (g - C (constantCoeff g))‖ ≤ 1 := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact hg I
    calc ‖coeff I (g - C (constantCoeff g))‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I‖ ≤ 1 * ρ ^ I.degree :=
          mul_le_mul hcI (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree h0 hx I) (norm_nonneg _) zero_le_one
      _ ≤ ρ := by rw [one_mul]; exact pow_le_of_le_one h0 h1.le (by omega)

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

omit [Algebra k P] in
lemma supNorm_le_of_forall_norm_evalAt_le {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) {C' : ℝ} (hC : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g‖ ≤ C') :
    Desingularization.NonarchimedeanAnalysis.supNorm g ≤ C' := by
  by_contra hlt; push_neg at hlt
  obtain ⟨x, hx, hgt⟩ := exists_mem_polydisc_supNorm_sub_lt_norm_eval honto hg (ε := Desingularization.NonarchimedeanAnalysis.supNorm g - C') (by linarith)
  have := hC x hx; linarith

lemma hasIntegralCoeffs_fiberCoeff_of_isPointwiseOrthonormalFrame {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) (a : Fin r') (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (frameCoeff hj (extendedCombination S hj (A a) h) I) := by
  have hb := hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj (isBounded_extendedCombination (hj := hj) (fun l => hF.bA a l) h) I
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm (frameCoeff hj (extendedCombination S hj (A a) h) I) ≤ 1 := by
    apply supNorm_le_of_forall_norm_evalAt_le honto hb
    intro x hx
    have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (frameCoeff hj (extendedCombination S hj (A a) h) I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (restrictFiberAt hj x (extendedCombination S hj (A a) h)) := by
      rw [← coeff_fiberAt_eq_evalTsum_fiberCoeff]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberAt_of_hasBoundedCoeffs hj hx (isBounded_extendedCombination (fun l => hF.bA a l) h)) _
    have h2 := (hF.on x hx (fun b => if b = a then 1 else 0) 1 zero_le_one).2 fun b => by
      split_ifs <;> simp
    rw [fiberNorm_frameCombination_eq_supNorm hx hF.bA] at h2
    have e : (∑ b, (if b = a then (1 : P) else 0) • restrictFiberAt hj x (extendedCombination S hj (A b) h)) =
        restrictFiberAt hj x (extendedCombination S hj (A a) h) := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e] at h2; linarith
  exact fun J => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb J).trans hle

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
