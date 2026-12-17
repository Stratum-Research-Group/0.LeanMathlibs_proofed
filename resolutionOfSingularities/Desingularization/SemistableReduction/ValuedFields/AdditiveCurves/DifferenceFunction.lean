import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.EvaluationDiscrepancy
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralJacobian
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra S R] (d : Derivation S R R)

lemma iterate_derivative_pow (x : R) (n : ℕ) : ∀ k ≤ n, ∃ r : R,
    (⇑d)^[k] (x ^ n) = ((n.descFactorial k : ℕ) : R) * x ^ (n - k) * (d x) ^ k + x ^ (n - k + 1) * r := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨r, hr⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    refine ⟨((n.descFactorial k : ℕ) : R) * ((k : R) * (d x) ^ (k - 1) * d (d x)) +
      ((m + 2 : ℕ) : R) * d x * r + x * d r, ?_⟩
    rw [Function.iterate_succ_apply', hr, hm, show n - (k + 1) = m by omega,
      show m + 1 + 1 = m + 2 by omega, show m + 1 = m + 1 from rfl]
    have hc : d ((n.descFactorial k : ℕ) : R) = 0 := by
      rw [← map_natCast (algebraMap S R)]; exact d.map_algebraMap _
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hc,
      mul_zero, add_zero, Nat.add_sub_cancel]
    rw [Nat.descFactorial_succ, hm]
    push_cast
    ring

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (τ : Fin j → GlobalFrames.series j P) (π : P)
variable {ρ : ℝ} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
  (hd : ∀ m, supNorm (τ m - X m) ≤ ‖π‖)
include hτ hρ0 hρ1 hπ0 hπ1 hd

lemma norm_coeff_le {f : GlobalFrames.series j P} (hf : IsBounded f) (J : Fin j →₀ ℕ) :
    ‖coeff J (discrepancyFunction τ π f)‖ ≤ supNorm f := by
  unfold discrepancyFunction
  rw [coeff_C_mul, norm_mul, norm_inv]
  have h := norm_coeff_comp_sub_le π hτ hρ0 hρ1 hπ0 hπ1 hd hf J
  have hπp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  calc ‖π‖⁻¹ * ‖coeff J (GlobalFrames.comparison τ f - f)‖ ≤ ‖π‖⁻¹ * (‖π‖ * supNorm f) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hπp.le)
    _ = supNorm f := by field_simp

lemma isIntegral_differenceFun {f : GlobalFrames.series j P} (hf : GlobalFrames.IsIntegral f) : GlobalFrames.IsIntegral (discrepancyFunction τ π f) := fun J =>
  (norm_coeff_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd ⟨1, hf⟩ J).trans (supNorm_le zero_le_one hf)

omit hd in
lemma differenceFun_sub {f g : GlobalFrames.series j P} (hf : IsBounded f) (hg : IsBounded g) :
    discrepancyFunction τ π (f - g) = discrepancyFunction τ π f - discrepancyFunction τ π g := by
  have := differenceFun_add τ π hτ hρ0 hρ1 hπ0 hπ1 (hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this; rw [this]; ring

lemma dist_iterate_le {f : GlobalFrames.series j P} (hf : GlobalFrames.IsIntegral f) (k : ℕ) :
    GlobalFrames.IsIntegral ((discrepancyFunction τ π)^[k] f) ∧ GlobalFrames.IsIntegral ((⇑(difference τ π))^[k] f) ∧
      ∀ J, ‖coeff J ((discrepancyFunction τ π)^[k] f - (⇑(difference τ π))^[k] f)‖ ≤ ‖π‖ := by
  have hτi : ∀ m, GlobalFrames.IsIntegral (τ m) := fun m => (hτ m).1
  induction k with
  | zero => exact ⟨hf, hf, fun J => by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, fun J => ?_⟩
    · rw [Function.iterate_succ_apply']; exact isIntegral_differenceFun τ π hτ hρ0 hρ1 hπ0 hπ1 hd h1
    · rw [Function.iterate_succ_apply']; exact isIntegral_delta τ π hπ0 hτi hd h2
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have e : discrepancyFunction τ π ((discrepancyFunction τ π)^[k] f) - difference τ π ((⇑(difference τ π))^[k] f) =
          discrepancyFunction τ π ((discrepancyFunction τ π)^[k] f - (⇑(difference τ π))^[k] f) + errorFunction τ π ((⇑(difference τ π))^[k] f) := by
        rw [differenceFun_sub τ π hτ hρ0 hρ1 hπ0 hπ1 ⟨1, h1⟩ ⟨1, h2⟩]; unfold errorFunction; ring
      rw [e, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (norm_coeff_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd (hasBoundedCoeffs_sub ⟨1, h1⟩ ⟨1, h2⟩) J).trans
          (supNorm_le (norm_nonneg _) h3)
      · exact (norm_evalFun_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd ⟨1, h2⟩ J).trans
          (mul_le_of_le_one_right (norm_nonneg _) (supNorm_le zero_le_one h2))

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
