import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SingleCoefficients
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma exists_integral_inv {y : GlobalFrames.series j P} (hy : GlobalFrames.IsIntegral y) (h1 : ‖constantCoeff y‖ = 1) :
    ∃ z : GlobalFrames.series j P, GlobalFrames.IsIntegral z ∧ y * z = 1 := by
  have hu : IsUnit (liftToIntegers y hy) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_integers_iff]
    have : ((constantCoeff (liftToIntegers y hy) : stalk P) : P) = constantCoeff y := by
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]; rfl
    rw [this, h1]
  obtain ⟨u, hu⟩ := hu
  refine ⟨map (stalk P).subtype (↑u⁻¹ : MvPowerSeries (Fin j) (stalk P)), isIntegral_map _, ?_⟩
  conv_lhs => rw [← map_liftIntegers y hy, ← hu]
  rw [← map_mul, Units.mul_inv, map_one]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p]

structure PerturbationHypotheses (p : ℕ) (τ : Fin j → GlobalFrames.series j P) (a₀ : Fin j) : Prop where
  int : ∀ m, GlobalFrames.IsIntegral (τ m)
  ne : constantCoeff (τ a₀) ≠ 0
  lt : ‖constantCoeff (τ a₀)‖ < 1
  disp : ∀ m, supNorm (τ m - X m) ≤ ‖constantCoeff (τ a₀)‖
  per : ∀ m, (GlobalFrames.comparison τ)^[p] (X m) = X m

variable {τ : Fin j → GlobalFrames.series j P} {a₀ : Fin j}

lemma PerturbationHypotheses.isAdmissible (H : PerturbationHypotheses p τ a₀) : IsAdmissible ‖constantCoeff (τ a₀)‖ τ := fun m => by
  refine ⟨H.int m, ?_⟩
  have hb : IsBounded (τ m - X m) := hasBoundedCoeffs_sub ⟨1, H.int m⟩ (hasBoundedCoeffs_X m)
  have := (norm_coeff_le_supNorm hb 0).trans (H.disp m)
  rwa [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, sub_zero] at this

noncomputable def PerturbationHypotheses.support (H : PerturbationHypotheses p τ a₀) : PrimeOrderData (baseAlgebra j P) p :=
  order (constantCoeff (τ a₀)) H.isAdmissible (norm_nonneg _) H.lt H.ne H.per

lemma PerturbationHypotheses.map_coe (H : PerturbationHypotheses p τ a₀) (f : baseAlgebra j P) :
    ((H.support.D f : baseAlgebra j P) : GlobalFrames.series j P) = discrepancyFunction τ (constantCoeff (τ a₀)) f := orderOf_derivation _ _ _ _ _ _ f

lemma PerturbationHypotheses.iterate_coe (H : PerturbationHypotheses p τ a₀) (k : ℕ) (f : baseAlgebra j P) :
    ((H.support.D^[k] f : baseAlgebra j P) : GlobalFrames.series j P) = (discrepancyFunction τ (constantCoeff (τ a₀)))^[k] (f : GlobalFrames.series j P) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', H.map_coe, ih]

lemma PerturbationHypotheses.map_const (H : PerturbationHypotheses p τ a₀) (c : P) : H.support.D (algebraMap P (baseAlgebra j P) c) = 0 := by
  apply Subtype.ext
  rw [H.map_coe]
  show discrepancyFunction τ _ (algebraMap P (GlobalFrames.series j P) c) = 0
  rw [algebraMap_powerSeries]; unfold discrepancyFunction; rw [comp_C, sub_self, mul_zero]

lemma PerturbationHypotheses.norm_map_le (H : PerturbationHypotheses p τ a₀) (f : baseAlgebra j P) (J : Fin j →₀ ℕ) :
    ‖coeff J ((H.support.D f : baseAlgebra j P) : GlobalFrames.series j P)‖ ≤ supNorm (f : GlobalFrames.series j P) := by
  rw [H.map_coe]
  exact norm_coeff_le τ _ H.isAdmissible (norm_nonneg _) H.lt H.ne H.lt.le H.disp f.2 J

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
