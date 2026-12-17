import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ArtinSchreierTranslation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → GlobalFrames.series j P} {ρ : ℝ}

noncomputable def truncation (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : baseAlgebra j P →+* baseAlgebra j P :=
  ((comparisonHom hτ hρ0 hρ1).codRestrict (bounded (Fin j) P)
    (fun f => hasBoundedCoeffs_comp hτ hρ0 hρ1.le f.2)).toRingHom

lemma cyclicTranslation_coe (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (f : baseAlgebra j P) :
    ((truncation hτ hρ0 hρ1 f : baseAlgebra j P) : GlobalFrames.series j P) = GlobalFrames.comparison τ f := rfl

lemma cyclicTranslation_iterate (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) (f : baseAlgebra j P) :
    (((truncation hτ hρ0 hρ1)^[n] f : baseAlgebra j P) : GlobalFrames.series j P) = (GlobalFrames.comparison τ)^[n] (f : GlobalFrames.series j P) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cyclicTranslation_coe, ih]

lemma periodic_of_X (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hper : ∀ m, (GlobalFrames.comparison τ)^[p] (X m) = X m) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    (GlobalFrames.comparison τ)^[p] f = f := by
  let τn : ℕ → Fin j → GlobalFrames.series j P := fun n m => (GlobalFrames.comparison τ)^[n] (X m)
  have hA : ∀ n, IsAdmissible ρ (τn n) := by
    intro n
    induction n with
    | zero => exact fun m => ⟨isIntegral_X m, by simp [τn, hρ0]⟩
    | succ n ih =>
      have := isAdmissible_comp hτ ih hρ0 hρ1.le
      convert this using 1
      funext m; simp only [τn]; rw [Function.iterate_succ_apply']
  have key : ∀ n, (GlobalFrames.comparison τ)^[n] f = GlobalFrames.comparison (τn n) f := by
    intro n
    induction n with
    | zero => simp only [Function.iterate_zero, id]; exact (comp_X_eq_self f).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, comp_comp hτ (hA n) hρ0 hρ1 hf]
      congr 1; funext m; simp only [τn]; rw [Function.iterate_succ_apply']
  rw [key p]
  have : τn p = fun m => X m := funext hper
  rw [this, comp_X_eq_self]

variable (π : P)

noncomputable def order (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0)
    (hper : ∀ m, (GlobalFrames.comparison τ)^[p] (X m) = X m) : PrimeOrderData (baseAlgebra j P) p where
  T := truncation hτ hρ0 hρ1
  π := algebraMap P (baseAlgebra j P) π
  D := fun f => algebraMap P (baseAlgebra j P) π⁻¹ * (truncation hτ hρ0 hρ1 f - f)
  hT := fun f => by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring
  hπ := fun x hx => by
    have : algebraMap P (baseAlgebra j P) π⁻¹ * (algebraMap P (baseAlgebra j P) π * x) = x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
    rw [← this, hx, mul_zero]
  Dπ := by
    have : truncation hτ hρ0 hρ1 (algebraMap P (baseAlgebra j P) π) = algebraMap P (baseAlgebra j P) π := by
      apply Subtype.ext; rw [cyclicTranslation_coe]
      show GlobalFrames.comparison τ (algebraMap P (GlobalFrames.series j P) π) = algebraMap P (GlobalFrames.series j P) π
      rw [algebraMap_powerSeries, comp_C]
    rw [this, sub_self, mul_zero]
  hp := fun f => Subtype.ext (by rw [cyclicTranslation_iterate, periodic_of_X hτ hρ0 hρ1 hper f.2])

lemma orderOf_derivation (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0)
    (hper : ∀ m, (GlobalFrames.comparison τ)^[p] (X m) = X m) (f : baseAlgebra j P) :
    (((order π hτ hρ0 hρ1 hπ0 hper).D f : baseAlgebra j P) : GlobalFrames.series j P) =
      C π⁻¹ * (GlobalFrames.comparison τ (f : GlobalFrames.series j P) - (f : GlobalFrames.series j P)) := by
  show ((algebraMap P (baseAlgebra j P) π⁻¹ * (truncation hτ hρ0 hρ1 f - f) : baseAlgebra j P) : GlobalFrames.series j P) = _
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, algebraMap_powerSeries,
    cyclicTranslation_coe]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {τ : Fin j → GlobalFrames.series j P} {ρ : ℝ} (π : P)

lemma isPerturbation_automorphism (hπ0 : π ≠ 0) (hτi : ∀ m, GlobalFrames.IsIntegral (τ m)) (hd : ∀ m, supNorm (τ m - X m) ≤ ‖π‖)
    (m : Fin j) :
    perturbation π (τ m) (X m) := by
  refine ⟨hτi m, isIntegral_X m, C π⁻¹ * (τ m - X m), fun I => ?_, ?_⟩
  · have hb : IsBounded (τ m - X m) := hasBoundedCoeffs_sub ⟨1, hτi m⟩ (hasBoundedCoeffs_X m)
    rw [coeff_C_mul, norm_mul, norm_inv]
    calc ‖π‖⁻¹ * ‖coeff I (τ m - X m)‖ ≤ ‖π‖⁻¹ * ‖π‖ :=
          mul_le_mul_of_nonneg_left ((norm_coeff_le_supNorm hb I).trans (hd m)) (inv_nonneg.2 (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hπ0)
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring

lemma norm_coeff_comp_sub_le (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0)
    (hπ1 : ‖π‖ ≤ 1)
    (hd : ∀ m, supNorm (τ m - X m) ≤ ‖π‖) {f : GlobalFrames.series j P} (hf : IsBounded f) (J : Fin j →₀ ℕ) :
    ‖coeff J (GlobalFrames.comparison τ f - f)‖ ≤ ‖π‖ * supNorm f := by
  have hX : IsAdmissible 0 (fun m => (X m : GlobalFrames.series j P)) := fun m => ⟨isIntegral_X m, by simp⟩
  have hs1 := summable_comp hτ hρ0 hρ1 hf J
  have hs2 := summable_comp hX le_rfl zero_lt_one hf J
  have e : coeff J f = coeff J (GlobalFrames.comparison (fun m => X m) f) := by rw [comp_X_eq_self]
  rw [map_sub, coeff_comp, e, coeff_comp, ← hs1.tsum_sub hs2]
  refine norm_tsum_le_of_le (mul_nonneg (norm_nonneg _) (supNorm_nonneg f)) (fun I => ?_)
  obtain ⟨-, -, R, hR, hRe⟩ := perturbation.monomial hπ1 (isPerturbation_automorphism π hπ0 (fun m => (hτ m).1) hd) I
  rw [← mul_sub, hRe, map_add, add_sub_cancel_left, coeff_C_mul, norm_mul, norm_mul, mul_comm]
  have h1 : ‖π‖ * ‖coeff J R‖ ≤ ‖π‖ :=
    le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])
  exact mul_le_mul h1 (norm_coeff_le_supNorm hf I) (norm_nonneg _) (norm_nonneg _)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
