import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ShearMatrices
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

noncomputable def IsSmallPeriodicSubstitution.pivotCoordinate (H : IsSmallPeriodicSubstitution p τ a₀) : BoundedSeries j P := Classical.choose H.exists_differenceOperator_D_eq_one

lemma IsSmallPeriodicSubstitution.difference_pivotCoordinate_eq_one (H : IsSmallPeriodicSubstitution p τ a₀) : H.differenceOperator.D H.pivotCoordinate = 1 := (Classical.choose_spec H.exists_differenceOperator_D_eq_one).1
lemma IsSmallPeriodicSubstitution.isInt_pivotCoordinate (H : IsSmallPeriodicSubstitution p τ a₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (Classical.choose_spec H.exists_differenceOperator_D_eq_one).2.1
lemma IsSmallPeriodicSubstitution.constantCoeff_pivotCoordinate (H : IsSmallPeriodicSubstitution p τ a₀) : constantCoeff (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
  (Classical.choose_spec H.exists_differenceOperator_D_eq_one).2.2.1
lemma IsSmallPeriodicSubstitution.norm_linearCoeff_pivotCoordinate_sub_le (H : IsSmallPeriodicSubstitution p τ a₀) (b : Fin j) :
    ‖coeff (Finsupp.single b 1) (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if b = a₀ then 1 else 0)‖ ≤ ‖constantCoeff (τ a₀)‖ :=
  (Classical.choose_spec H.exists_differenceOperator_D_eq_one).2.2.2 b

noncomputable def boundedVar (m : Fin j) : BoundedSeries j P := ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩

noncomputable def IsSmallPeriodicSubstitution.decompSequence (H : IsSmallPeriodicSubstitution p τ a₀) (m : Fin j) : ℕ → BoundedSeries j P :=
  Classical.choose (H.differenceOperator.exists_sum_fallingBinomial H.difference_pivotCoordinate_eq_one (boundedVar m))

lemma IsSmallPeriodicSubstitution.difference_decompSequence_eq_zero (H : IsSmallPeriodicSubstitution p τ a₀) (m : Fin j) (i : ℕ) : H.differenceOperator.D (H.decompSequence m i) = 0 :=
  (Classical.choose_spec (H.differenceOperator.exists_sum_fallingBinomial H.difference_pivotCoordinate_eq_one (boundedVar m))).1 i
lemma IsSmallPeriodicSubstitution.boundedVar_eq_sum_decompSequence (H : IsSmallPeriodicSubstitution p τ a₀) (m : Fin j) :
    boundedVar m = ∑ i ∈ Finset.range p, H.decompSequence m i * H.differenceOperator.fallingBinomial H.pivotCoordinate i :=
  (Classical.choose_spec (H.differenceOperator.exists_sum_fallingBinomial H.difference_pivotCoordinate_eq_one (boundedVar m))).2

lemma IsSmallPeriodicSubstitution.isInt_decompSequence (H : IsSmallPeriodicSubstitution p τ a₀) (m : Fin j) : ∀ i < p, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.decompSequence m i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  H.isInt_components_of_eq_sum H.isInt_pivotCoordinate H.difference_pivotCoordinate_eq_one (boundedVar m) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m) (H.decompSequence m) (H.difference_decompSequence_eq_zero m) (H.boundedVar_eq_sum_decompSequence m)

noncomputable def IsSmallPeriodicSubstitution.coordinates (H : IsSmallPeriodicSubstitution p τ a₀) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  if m = a₀ then (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  else (H.decompSequence m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C (constantCoeff (H.decompSequence m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

lemma IsSmallPeriodicSubstitution.isInt_coordinates (H : IsSmallPeriodicSubstitution p τ a₀) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.coordinates m) := by
  unfold IsSmallPeriodicSubstitution.coordinates; split_ifs
  · exact H.isInt_pivotCoordinate
  · have hz := H.isInt_decompSequence m 0 hp.out.pos
    rw [sub_eq_add_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hz (fun I => ?_)
    rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs hz) I

lemma IsSmallPeriodicSubstitution.constantCoeff_coordinates (H : IsSmallPeriodicSubstitution p τ a₀) (m : Fin j) : constantCoeff (H.coordinates m) = 0 := by
  unfold IsSmallPeriodicSubstitution.coordinates; split_ifs
  · exact H.constantCoeff_pivotCoordinate
  · rw [map_sub, constantCoeff_C, sub_self]

lemma IsSmallPeriodicSubstitution.coe_shiftOperator_eq_comp (H : IsSmallPeriodicSubstitution p τ a₀) (f : BoundedSeries j P) : ((H.differenceOperator.T f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f := rfl

lemma IsSmallPeriodicSubstitution.comp_coordinates_eq_add (H : IsSmallPeriodicSubstitution p τ a₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (H.coordinates m) = H.coordinates m + if m = a₀ then C (constantCoeff (τ a₀)) else 0 := by
  unfold IsSmallPeriodicSubstitution.coordinates
  by_cases hm : m = a₀
  · rw [if_pos hm, if_pos hm, ← H.coe_shiftOperator_eq_comp, H.differenceOperator.hT, H.difference_pivotCoordinate_eq_one, mul_one]
    show (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + ((H.differenceOperator.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
    rw [H.coe_uniformizer_eq_C]
  · simp only [hm, if_false, add_zero]
    have hz : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H.decompSequence m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (H.decompSequence m 0).2
    rw [comp_sub_of_admissible H.isAdmissible (norm_nonneg _) H.lt hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, ← H.coe_shiftOperator_eq_comp,
      H.differenceOperator.endo_eq_self_of_divDiff_eq_zero (H.difference_decompSequence_eq_zero m 0)]

lemma IsSmallPeriodicSubstitution.norm_linearCoeff_coordinates_sub_shearMatrix_le (H : IsSmallPeriodicSubstitution p τ a₀) (m c : Fin j) :
    ‖coeff (Finsupp.single c 1) (H.coordinates m) -
      shearMatrix a₀ (fun m => constantCoeff (H.decompSequence m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c‖ ≤ ‖constantCoeff (τ a₀)‖ := by
  by_cases hm : m = a₀
  · subst hm
    have e : shearMatrix m (fun m => constantCoeff (H.decompSequence m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c = if c = m then 1 else 0 := by
      simp only [shearMatrix, Matrix.of_apply, if_true, zero_mul, sub_zero]
      by_cases h : c = m
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [e]
    unfold IsSmallPeriodicSubstitution.coordinates; rw [if_pos rfl]
    exact H.norm_linearCoeff_pivotCoordinate_sub_le c
  · have e : shearMatrix a₀ (fun m => constantCoeff (H.decompSequence m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c =
        (if m = c then 1 else 0) - constantCoeff (H.decompSequence m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0) := by
      simp only [shearMatrix, Matrix.of_apply, if_neg hm]
    have ex : coeff (Finsupp.single c 1) (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if m = c then 1 else 0 := by
      rw [coeff_X]
      by_cases h : m = c
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'; exact h ((Finsupp.single_left_inj one_ne_zero).1 h').symm
    rw [e, ← ex]
    unfold IsSmallPeriodicSubstitution.coordinates; rw [if_neg hm, map_sub, coeff_C, if_neg (by simp), sub_zero]
    exact H.norm_linearCoeff_decomp_zero_sub_le H.isInt_pivotCoordinate H.constantCoeff_pivotCoordinate H.norm_linearCoeff_pivotCoordinate_sub_le (boundedVar m) (H.decompSequence m) (H.isInt_decompSequence m) (H.boundedVar_eq_sum_decompSequence m) c

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
