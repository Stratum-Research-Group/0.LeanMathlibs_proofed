import Desingularization.LogResolution.UniformizationStates.ShearMatrix
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

noncomputable def IsPeriodicContraction.pivotCoordinate (H : IsPeriodicContraction p τ a₀) : BoundedSeries j P := Classical.choose H.exists_divDiff_eq_one

lemma IsPeriodicContraction.divDiff_pivotCoordinate (H : IsPeriodicContraction p τ a₀) : H.ordP.D H.pivotCoordinate = 1 := (Classical.choose_spec H.exists_divDiff_eq_one).1
lemma IsPeriodicContraction.hasIntegralCoeffs_pivotCoordinate (H : IsPeriodicContraction p τ a₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (Classical.choose_spec H.exists_divDiff_eq_one).2.1
lemma IsPeriodicContraction.constantCoeff_pivotCoordinate (H : IsPeriodicContraction p τ a₀) : constantCoeff (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
  (Classical.choose_spec H.exists_divDiff_eq_one).2.2.1
lemma IsPeriodicContraction.norm_coeff_single_pivotCoordinate_sub_le (H : IsPeriodicContraction p τ a₀) (b : Fin j) :
    ‖coeff (Finsupp.single b 1) (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if b = a₀ then 1 else 0)‖ ≤ ‖constantCoeff (τ a₀)‖ :=
  (Classical.choose_spec H.exists_divDiff_eq_one).2.2.2 b

noncomputable def boundedX (m : Fin j) : BoundedSeries j P := ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩

noncomputable def IsPeriodicContraction.decompSeq (H : IsPeriodicContraction p τ a₀) (m : Fin j) : ℕ → BoundedSeries j P :=
  Classical.choose (H.ordP.exists_sum_fallingBinomial H.divDiff_pivotCoordinate (boundedX m))

lemma IsPeriodicContraction.divDiff_decompSeq (H : IsPeriodicContraction p τ a₀) (m : Fin j) (i : ℕ) : H.ordP.D (H.decompSeq m i) = 0 :=
  (Classical.choose_spec (H.ordP.exists_sum_fallingBinomial H.divDiff_pivotCoordinate (boundedX m))).1 i
lemma IsPeriodicContraction.boundedX_eq_sum_decompSeq (H : IsPeriodicContraction p τ a₀) (m : Fin j) :
    boundedX m = ∑ i ∈ Finset.range p, H.decompSeq m i * H.ordP.fallingBinomial H.pivotCoordinate i :=
  (Classical.choose_spec (H.ordP.exists_sum_fallingBinomial H.divDiff_pivotCoordinate (boundedX m))).2

lemma IsPeriodicContraction.hasIntegralCoeffs_decompSeq (H : IsPeriodicContraction p τ a₀) (m : Fin j) : ∀ i < p, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.decompSeq m i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  H.hasIntegralCoeffs_components_of_eq_sum H.hasIntegralCoeffs_pivotCoordinate H.divDiff_pivotCoordinate (boundedX m) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m) (H.decompSeq m) (H.divDiff_decompSeq m) (H.boundedX_eq_sum_decompSeq m)

noncomputable def IsPeriodicContraction.coordinates (H : IsPeriodicContraction p τ a₀) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  if m = a₀ then (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  else (H.decompSeq m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C (constantCoeff (H.decompSeq m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

lemma IsPeriodicContraction.hasIntegralCoeffs_coordinates (H : IsPeriodicContraction p τ a₀) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.coordinates m) := by
  unfold IsPeriodicContraction.coordinates; split_ifs
  · exact H.hasIntegralCoeffs_pivotCoordinate
  · have hz := H.hasIntegralCoeffs_decompSeq m 0 hp.out.pos
    rw [sub_eq_add_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hz (fun I => ?_)
    rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs hz) I

lemma IsPeriodicContraction.constantCoeff_coordinates (H : IsPeriodicContraction p τ a₀) (m : Fin j) : constantCoeff (H.coordinates m) = 0 := by
  unfold IsPeriodicContraction.coordinates; split_ifs
  · exact H.constantCoeff_pivotCoordinate
  · rw [map_sub, constantCoeff_C, sub_self]

lemma IsPeriodicContraction.coe_endo (H : IsPeriodicContraction p τ a₀) (f : BoundedSeries j P) : ((H.ordP.T f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f := rfl

lemma IsPeriodicContraction.comp_coordinates (H : IsPeriodicContraction p τ a₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (H.coordinates m) = H.coordinates m + if m = a₀ then C (constantCoeff (τ a₀)) else 0 := by
  unfold IsPeriodicContraction.coordinates
  by_cases hm : m = a₀
  · rw [if_pos hm, if_pos hm, ← H.coe_endo, H.ordP.hT, H.divDiff_pivotCoordinate, mul_one]
    show (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + ((H.ordP.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
    rw [H.coe_π]
  · simp only [hm, if_false, add_zero]
    have hz : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H.decompSeq m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (H.decompSeq m 0).2
    rw [comp_sub_of_hasBoundedCoeffs H.isAdmissibleSubst (norm_nonneg _) H.lt hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, ← H.coe_endo,
      H.ordP.endo_eq_self_of_divDiff_eq_zero (H.divDiff_decompSeq m 0)]

lemma IsPeriodicContraction.norm_coeff_single_coordinates_sub_shearMatrix_le (H : IsPeriodicContraction p τ a₀) (m c : Fin j) :
    ‖coeff (Finsupp.single c 1) (H.coordinates m) -
      shearMatrix a₀ (fun m => constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c‖ ≤ ‖constantCoeff (τ a₀)‖ := by
  by_cases hm : m = a₀
  · subst hm
    have e : shearMatrix m (fun m => constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c = if c = m then 1 else 0 := by
      simp only [shearMatrix, Matrix.of_apply, if_true, zero_mul, sub_zero]
      by_cases h : c = m
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [e]
    unfold IsPeriodicContraction.coordinates; rw [if_pos rfl]
    exact H.norm_coeff_single_pivotCoordinate_sub_le c
  · have e : shearMatrix a₀ (fun m => constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c =
        (if m = c then 1 else 0) - constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0) := by
      simp only [shearMatrix, Matrix.of_apply, if_neg hm]
    have ex : coeff (Finsupp.single c 1) (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if m = c then 1 else 0 := by
      rw [coeff_X]
      by_cases h : m = c
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'; exact h ((Finsupp.single_left_inj one_ne_zero).1 h').symm
    rw [e, ← ex]
    unfold IsPeriodicContraction.coordinates; rw [if_neg hm, map_sub, coeff_C, if_neg (by simp), sub_zero]
    exact H.norm_coeff_single_component_zero_sub_le H.hasIntegralCoeffs_pivotCoordinate H.constantCoeff_pivotCoordinate H.norm_coeff_single_pivotCoordinate_sub_le (boundedX m) (H.decompSeq m) (H.hasIntegralCoeffs_decompSeq m) (H.boundedX_eq_sum_decompSeq m) c

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients
