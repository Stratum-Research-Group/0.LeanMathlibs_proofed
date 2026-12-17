import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.DegreeReduction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReducedFormOverField
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {M : ℕ} {x : Fin M → P}
  {R : Type u} [NormedField R] [IsUltrametricDist R] [CompleteSpace R] {φ : K' →+* R} {z : Fin M → R}

lemma norm_generator (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ c ∈ K', ‖c‖ = r)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hrel : relationOverField K' x)
    (hzr : ∀ G : MvPolynomial (Fin M) K', MvPolynomial.eval₂ K'.subtype x G = 0 →
      MvPolynomial.eval₂ φ z G = 0)
    {g : MvPowerSeries (Fin M) K'} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (hg0 : evalRing K'.subtype x g = 0) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∃ (g' : MvPowerSeries (Fin M) K') (μ : K'), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g' ∧
      evalRing K'.subtype x g' = 0 ∧ (∀ I, ‖coeff I g'‖ ≤ θ) ∧ ‖μ‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g ∧
      ∀ c, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c → evalRing φ z (c * g) = evalRing φ z ((μ • c) * g') := by
  classical
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [norm_one]
  have hgb : IsBounded g := isBounded_of_isRestricted hg
  by_cases hg00 : g = 0
  · subst hg00
    refine ⟨0, le_rfl, one_pos, 0, 0, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero, evalRestricted_zero, fun I => by simp, ?_, fun c _ => by simp⟩
    rw [supNorm_zero, norm_zero]
  have hpos : 0 < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := supNorm_pos hgb hg00
  obtain ⟨l0, hl0K, hl0⟩ := hnorm (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g)⁻¹ (inv_nonneg.2 hpos.le)
  set l : K' := ⟨l0, hl0K⟩
  have hl : ‖l‖ = (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g)⁻¹ := hl0
  have hlne : l ≠ 0 := by
    intro h; rw [h, norm_zero] at hl; exact (inv_pos.2 hpos).ne' hl.symm
  have hgn : ∀ I, ‖coeff I (l • g)‖ ≤ 1 := fun I => by
    rw [coeff_smul, norm_mul, hl]
    calc (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g)⁻¹ * ‖coeff I g‖ ≤ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g)⁻¹ * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g :=
          mul_le_mul_of_nonneg_left (norm_coeff_le_supNorm hgb I) (inv_nonneg.2 hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hgnR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (l • g) := isRestricted_smul l hg
  have hgn0 : evalRing K'.subtype x (l • g) = 0 := by
    rw [smul_eq_C_mul, evalRestricted_mul map_sub h1P hx (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C l) hg, hg0, mul_zero]
  obtain ⟨θ, hθ0, hθ1, g', hg'R, hg'0, hg'θ, hg'z⟩ := exists_of_lower_degree hx hφ hz hrel hzr hgnR hgn0 hgn
  refine ⟨θ, hθ0, hθ1, g', l⁻¹, hg'R, hg'0, hg'θ, ?_, fun c hc => ?_⟩
  · rw [norm_inv, hl, inv_inv]
  · have e : c * g = (l⁻¹ • c) * (l • g) := by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hlne, one_smul]
    rw [e, evalRestricted_mul hφ h1R hz (isRestricted_smul _ hc) hgnR, evalRestricted_mul hφ h1R hz (isRestricted_smul _ hc) hg'R, hg'z]

set_option maxHeartbeats 850000 in
lemma exists_reduced_form (hT : tateAlgebra.{u}) [CompleteSpace K'] (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ c ∈ K', ‖c‖ = r)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hrel : relationOverField K' x)
    (hzr : ∀ G : MvPolynomial (Fin M) K', MvPolynomial.eval₂ K'.subtype x G = 0 →
      MvPolynomial.eval₂ φ z G = 0) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∀ D : MvPowerSeries (Fin M) K', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted D → evalRing K'.subtype x D = 0 →
      ∃ D', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted D' ∧ evalRing K'.subtype x D' = 0 ∧ (∀ I, ‖coeff I D'‖ ≤ θ * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D) ∧
        evalRing φ z D' = evalRing φ z D := by
  classical
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [norm_one]
  let S : Set (Fin 1 → MvPowerSeries (Fin M) K') := {v | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (v 0) ∧ evalRing K'.subtype x (v 0) = 0}
  have hS0 : (0 : Fin 1 → MvPowerSeries (Fin M) K') ∈ S := ⟨Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero, evalRestricted_zero⟩
  have hSadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := fun a ha b hb =>
    ⟨isRestricted_add ha.1 hb.1, by
      simp only [Pi.add_apply]; rw [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.eval_add map_sub h1P hx ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  have hSsmul : ∀ c : MvPowerSeries (Fin M) K', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c → ∀ a ∈ S, c • a ∈ S := fun c hc a ha =>
    ⟨by simpa using isRestricted_mul hc ha.1, by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [evalRestricted_mul map_sub h1P hx hc ha.1, ha.2, mul_zero]⟩
  obtain ⟨t, gs, hgs, hrep⟩ := hT K' M 1 S (fun a ha i => by
      rw [Subsingleton.elim i 0]; exact ha.1) hS0 hSadd hSsmul
  choose θs hθ0 hθ1 g' μ hg'R hg'0 hg'θ hμ hcz using fun l =>
    norm_generator hnorm hx hφ hz hrel hzr (hgs l).1 (hgs l).2
  obtain ⟨θ, hθ0', hθ1', hθ⟩ := exists_max_of_finite θs hθ1
  refine ⟨θ, hθ0', hθ1', fun D hD hD0 => ?_⟩
  obtain ⟨c, hcR, hceq, hcb⟩ := hrep (fun _ => D) ⟨hD, hD0⟩
  have hDe : D = ∑ l, c l * gs l 0 := by
    have := congrFun hceq 0
    simpa [Finset.sum_apply] using this
  have hcb' : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c l) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (gs l 0) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D := fun l => by
    have := hcb l 0; simpa using this
  have hR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted ((μ l • c l) * g' l) := fun l => isRestricted_mul (isRestricted_smul _ (hcR l)) (hg'R l)
  refine ⟨∑ l, (μ l • c l) * g' l, isRestricted_sum _ _ fun l _ => hR l, ?_, fun I => ?_, ?_⟩
  · rw [evalRestricted_sum map_sub h1P hx _ _ fun l _ => hR l]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [evalRestricted_mul map_sub h1P hx
      (a := μ l • c l) (b := g' l) (isRestricted_smul _ (hcR l)) (hg'R l), hg'0 l, mul_zero]
  · rw [_root_.map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hθ0' (supNorm_nonneg D)) fun l _ => ?_
    have hA : ∀ J, ‖coeff J (μ l • c l)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (gs l 0) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c l) := fun J => by
      rw [coeff_smul, norm_mul]
      exact mul_le_mul (hμ l) (norm_coeff_le_supNorm (isBounded_of_isRestricted (hcR l)) J) (norm_nonneg _) (supNorm_nonneg _)
    refine (norm_coeff_mul_le (mul_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) (hθ0 l) hA (hg'θ l) I).trans ?_
    rw [mul_comm θ]
    refine mul_le_mul ?_ (hθ l) (hθ0 l) (supNorm_nonneg _)
    rw [mul_comm]; exact hcb' l
  · rw [evalRestricted_sum hφ h1R hz _ _ fun l _ => hR l, hDe,
      evalRestricted_sum hφ h1R hz _ _ fun l _ => isRestricted_mul (hcR l) (hgs l).1]
    exact Finset.sum_congr rfl fun l _ => (hcz l (c l) (hcR l)).symm

theorem exists_eval_eq_zero (hT : tateAlgebra.{u}) [CompleteSpace K'] (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ c ∈ K', ‖c‖ = r)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hrel : relationOverField K' x)
    (hzr : ∀ G : MvPolynomial (Fin M) K', MvPolynomial.eval₂ K'.subtype x G = 0 →
      MvPolynomial.eval₂ φ z G = 0)
    {D : MvPowerSeries (Fin M) K'} (hD : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted D) (hD0 : evalRing K'.subtype x D = 0) :
    evalRing φ z D = 0 := by
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [norm_one]
  obtain ⟨θ, hθ0, hθ1, hred⟩ := exists_reduced_form hT hnorm hx hφ hz hrel hzr
  have key : ∀ n : ℕ, ∃ Dn, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted Dn ∧ evalRing K'.subtype x Dn = 0 ∧
      (∀ I, ‖coeff I Dn‖ ≤ θ ^ n * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D) ∧ evalRing φ z Dn = evalRing φ z D := by
    intro n
    induction n with
    | zero => exact ⟨D, hD, hD0, fun I => by simpa using norm_coeff_le_supNorm (isBounded_of_isRestricted hD) I, rfl⟩
    | succ n ih =>
      obtain ⟨Dn, hR, h0, hb, he⟩ := ih
      obtain ⟨D', hR', h0', hb', he'⟩ := hred Dn hR h0
      refine ⟨D', hR', h0', fun I => (hb' I).trans ?_, he'.trans he⟩
      calc θ * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm Dn ≤ θ * (θ ^ n * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D) :=
            mul_le_mul_of_nonneg_left (supNorm_le (mul_nonneg (pow_nonneg hθ0 n) (supNorm_nonneg D)) hb) hθ0
        _ = θ ^ (n + 1) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D := by ring
  have hle : ∀ N : ℕ, ‖evalRing φ z D‖ ≤ θ ^ N * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D := fun N => by
    obtain ⟨Dn, -, -, hb, he⟩ := key N
    rw [← he]
    exact norm_evalRestricted_le hφ h1R hz (mul_nonneg (pow_nonneg hθ0 N) (supNorm_nonneg D)) hb
  rw [← norm_le_zero_iff]
  have ht : Filter.Tendsto (fun N : ℕ => θ ^ N * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D) Filter.atTop (nhds (0 * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const _
  rw [zero_mul] at ht
  exact ge_of_tendsto' ht hle

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReducedFormOverField
