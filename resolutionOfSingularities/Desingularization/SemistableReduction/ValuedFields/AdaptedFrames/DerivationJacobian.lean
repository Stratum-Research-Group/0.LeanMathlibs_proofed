import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralSubringOfSupNorm
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

noncomputable def jacobian (t : Fin j → series j P) : Matrix (Fin j) (Fin j) (series j P) := Matrix.of fun l k => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k (t l)

noncomputable def norm (t : Fin j → series j P) : Matrix (Fin j) (Fin j) (series j P) :=
  (jacobian t).det⁻¹ • (jacobian t).adjugate

lemma ideal_mul_norm {t : Fin j → series j P} (h : constantCoeff (jacobian t).det ≠ 0) : jacobian t * norm t = 1 := by
  rw [norm, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, MvPowerSeries.inv_mul_cancel _ h, one_smul]

lemma isIntegral_det_adjugate {t : Fin j → series j P} (ht : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (t l)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (jacobian t).det ∧ ∀ k l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral ((jacobian t).adjugate k l) := by
  let B : Matrix (Fin j) (Fin j) (integralSubring j P) := Matrix.of fun l k => ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k (t l), isIntegral_pderiv (ht l) k⟩
  have hB : (integralSubring j P).subtype.mapMatrix B = jacobian t := by ext l k; rfl
  refine ⟨?_, fun k l => ?_⟩
  · rw [← hB, ← RingHom.map_det]; exact (B.det).2
  · rw [← hB, ← RingHom.map_adjugate]; exact (B.adjugate k l).2

lemma norm_isIntegral {t : Fin j → series j P} (ht : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (t l)) (h1 : ‖constantCoeff (jacobian t).det‖ = 1)
    (k l : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (norm t k l) := by
  rw [norm, Matrix.smul_apply, smul_eq_mul]
  exact isIntegral_mul (isIntegral_inv (isIntegral_det_adjugate ht).1 h1) ((isIntegral_det_adjugate ht).2 k l)

noncomputable def derivation (t : Fin j → series j P) (i : Fin j) : series j P →+ series j P where
  toFun f := ∑ k, norm t k i * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k f
  map_zero' := by simp [pderiv_eq]
  map_add' f g := by simp [pderiv_add, mul_add, Finset.sum_add_distrib]

lemma supNorm_partialDeriv_le {x : series j P} (hx : IsBounded x) (k : Fin j) : supNorm (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k x) ≤ supNorm x :=
  supNorm_le (supNorm_nonneg _) fun K => (norm_coeff_pderiv_le k x K).trans (norm_coeff_le_supNorm hx _)

theorem derivation_conditions {p : ℕ} [Fact p.Prime] [CharP P p] {t : Fin j → series j P} (ht : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (t l))
    (h1 : ‖constantCoeff (jacobian t).det‖ = 1) : IsValuedDerivation (smallElements j P) t (derivation t) p where
  leib i a b := by
    simp only [derivation, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp_rw [pderiv_eq, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  dt i l := by
    have h0 : constantCoeff (jacobian t).det ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    have := congrFun (congrFun (ideal_mul_norm h0) l) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [jacobian, Matrix.of_apply] at this
    show ∑ k, norm t k i * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k (t l) = _
    rw [show (∑ k, norm t k i * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k (t l)) = ∑ k, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k (t l) * norm t k i from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
    by_cases hil : i = l
    · subst hil; simp
    · simp [hil, Ne.symm hil]
  da i x hx := by
    show ∑ k, norm t k i * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k x ∈ smallElements j P
    refine AddSubgroup.sum_mem (smallElements j P) fun k _ => ?_
    have hN := norm_isIntegral ht h1 k i
    refine ⟨hasBoundedCoeffs_mul (isIntegral_of_bddAbove hN) (isBounded_pderiv hx.1 k), ?_⟩
    calc supNorm (norm t k i * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k x) ≤ supNorm (norm t k i) * supNorm (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k x) :=
          supNorm_mul_le (isIntegral_of_bddAbove hN) (isBounded_pderiv hx.1 k)
      _ ≤ 1 * supNorm x := mul_le_mul (supNorm_le_of_isIntegral hN) (supNorm_partialDeriv_le hx.1 k) (supNorm_nonneg _) zero_le_one
      _ < 1 := by rw [one_mul]; exact hx.2
  ta l x hx := by
    refine ⟨hasBoundedCoeffs_mul (isIntegral_of_bddAbove (ht l)) hx.1, ?_⟩
    calc supNorm (t l * x) ≤ supNorm (t l) * supNorm x := supNorm_mul_le (isIntegral_of_bddAbove (ht l)) hx.1
      _ ≤ 1 * supNorm x := mul_le_mul_of_nonneg_right (supNorm_le_of_isIntegral (ht l)) (supNorm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx.2
  nn n h0 hlt x hx := by
    have hn1 : ‖(n : P)‖ = 1 := norm_natCast_eq_one h0 hlt
    have hn0 : (n : P) ≠ 0 := by intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1
    have hc : (n : series j P) = C (n : P) := (map_natCast C n).symm
    have hbx : IsBounded x := by
      have e : x = C (n : P)⁻¹ * ((n : series j P) * x) := by
        rw [hc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn0, map_one, one_mul]
      rw [e]; exact hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) hx.1
    refine ⟨hbx, ?_⟩
    have := hx.2
    rwa [hc, ← smul_eq_C_mul, supNorm_smul _ hbx, hn1, one_mul] at this

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
