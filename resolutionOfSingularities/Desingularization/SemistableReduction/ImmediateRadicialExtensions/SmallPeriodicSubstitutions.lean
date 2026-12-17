import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IteratedDisplacementDerivation
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma exists_isIntegral_mul_eq_one {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs y) (h1 : ‖constantCoeff y‖ = 1) :
    ∃ z : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs z ∧ y * z = 1 := by
  have hu : IsUnit (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.liftToIntegers y hy) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff]
    have : ((constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.liftToIntegers y hy) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = constantCoeff y := by
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]; rfl
    rw [this, h1]
  obtain ⟨u, hu⟩ := hu
  refine ⟨map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (↑u⁻¹ : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_map_subtype _, ?_⟩
  conv_lhs => rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.map_subtype_liftToIntegers y hy, ← hu]
  rw [← map_mul, Units.mul_inv, map_one]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p]

structure IsSmallPeriodicSubstitution (p : ℕ) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a₀ : Fin j) : Prop where
  int : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)
  ne : constantCoeff (τ a₀) ≠ 0
  lt : ‖constantCoeff (τ a₀)‖ < 1
  disp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖constantCoeff (τ a₀)‖
  per : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m

variable {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsSmallPeriodicSubstitution.isAdmissible (H : IsSmallPeriodicSubstitution p τ a₀) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖constantCoeff (τ a₀)‖ τ := fun m => by
  refine ⟨H.int m, ?_⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (τ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, H.int m⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0).trans (H.disp m)
  rwa [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, sub_zero] at this

noncomputable def IsSmallPeriodicSubstitution.differenceOperator (H : IsSmallPeriodicSubstitution p τ a₀) : Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData (BoundedSeries j P) p :=
  substDifferenceOperator (constantCoeff (τ a₀)) H.isAdmissible (norm_nonneg _) H.lt H.ne H.per

lemma IsSmallPeriodicSubstitution.coe_differenceOperator_D (H : IsSmallPeriodicSubstitution p τ a₀) (f : BoundedSeries j P) :
    ((H.differenceOperator.D f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = differenceQuotient τ (constantCoeff (τ a₀)) f := coe_substDifferenceOperator_D _ _ _ _ _ _ f

lemma IsSmallPeriodicSubstitution.coe_differenceOperator_D_iterate (H : IsSmallPeriodicSubstitution p τ a₀) (k : ℕ) (f : BoundedSeries j P) :
    ((H.differenceOperator.D^[k] f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (differenceQuotient τ (constantCoeff (τ a₀)))^[k] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', H.coe_differenceOperator_D, ih]

lemma IsSmallPeriodicSubstitution.differenceOperator_D_algebraMap (H : IsSmallPeriodicSubstitution p τ a₀) (c : P) : H.differenceOperator.D (algebraMap P (BoundedSeries j P) c) = 0 := by
  apply Subtype.ext
  rw [H.coe_differenceOperator_D]
  show differenceQuotient τ _ (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = 0
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]; unfold differenceQuotient; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, sub_self, mul_zero]

lemma IsSmallPeriodicSubstitution.norm_coeff_differenceOperator_D_le (H : IsSmallPeriodicSubstitution p τ a₀) (f : BoundedSeries j P) (J : Fin j →₀ ℕ) :
    ‖coeff J ((H.differenceOperator.D f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [H.coe_differenceOperator_D]
  exact norm_coeff_differenceQuotient_le τ _ H.isAdmissible (norm_nonneg _) H.lt H.ne H.lt.le H.disp f.2 J

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
