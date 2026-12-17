import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormMatrixDeterminant
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → GlobalFrames.series j P} {a₀ : Fin j}

noncomputable def PerturbationHypotheses.h (H : PerturbationHypotheses p τ a₀) : baseAlgebra j P := Classical.choose H.exists_solution

lemma PerturbationHypotheses.correction_map (H : PerturbationHypotheses p τ a₀) : H.support.D H.h = 1 := (Classical.choose_spec H.exists_solution).1

lemma PerturbationHypotheses.isIntegral_correction (H : PerturbationHypotheses p τ a₀) : GlobalFrames.IsIntegral (H.h : GlobalFrames.series j P) :=
  (Classical.choose_spec H.exists_solution).2.1

lemma PerturbationHypotheses.correction_const (H : PerturbationHypotheses p τ a₀) : constantCoeff (H.h : GlobalFrames.series j P) = 0 :=
  (Classical.choose_spec H.exists_solution).2.2.1

lemma PerturbationHypotheses.isLinear_correction (H : PerturbationHypotheses p τ a₀) (b : Fin j) :
    ‖coeff (Finsupp.single b 1) (H.h : GlobalFrames.series j P) - (if b = a₀ then 1 else 0)‖ ≤ ‖constantCoeff (τ a₀)‖ :=
  (Classical.choose_spec H.exists_solution).2.2.2 b

noncomputable def xBound (m : Fin j) : baseAlgebra j P := ⟨X m, hasBoundedCoeffs_X m⟩

noncomputable def PerturbationHypotheses.z (H : PerturbationHypotheses p τ a₀) (m : Fin j) : ℕ → baseAlgebra j P :=
  Classical.choose (H.support.exists_decomposition H.correction_map (xBound m))

lemma PerturbationHypotheses.sequence_map (H : PerturbationHypotheses p τ a₀) (m : Fin j) (i : ℕ) : H.support.D (H.z m i) = 0 :=
  (Classical.choose_spec (H.support.exists_decomposition H.correction_map (xBound m))).1 i

lemma PerturbationHypotheses.sum_sequence (H : PerturbationHypotheses p τ a₀) (m : Fin j) :
    xBound m = ∑ i ∈ Finset.range p, H.z m i * H.support.leadingCoeff H.h i :=
  (Classical.choose_spec (H.support.exists_decomposition H.correction_map (xBound m))).2

lemma PerturbationHypotheses.isIntegral_sequence (H : PerturbationHypotheses p τ a₀) (m : Fin j) : ∀ i < p, GlobalFrames.IsIntegral (H.z m i : GlobalFrames.series j P) :=
  H.isIntegral_point H.isIntegral_correction H.correction_map (xBound m) (isIntegral_X m) (H.z m) (H.sequence_map m) (H.sum_sequence m)

noncomputable def PerturbationHypotheses.v (H : PerturbationHypotheses p τ a₀) (m : Fin j) : GlobalFrames.series j P :=
  if m = a₀ then (H.h : GlobalFrames.series j P)
  else (H.z m 0 : GlobalFrames.series j P) - C (constantCoeff (H.z m 0 : GlobalFrames.series j P))

lemma PerturbationHypotheses.isIntegral_vector (H : PerturbationHypotheses p τ a₀) (m : Fin j) : GlobalFrames.IsIntegral (H.v m) := by
  unfold PerturbationHypotheses.v; split_ifs
  · exact H.isIntegral_correction
  · have hz := H.isIntegral_sequence m 0 hp.out.pos
    rw [sub_eq_add_neg]
    refine isIntegral_add hz (fun I => ?_)
    rw [map_neg, norm_neg]; exact isIntegral_C (norm_constantCoeff_le_of_isIntegral hz) I

lemma PerturbationHypotheses.vector_const (H : PerturbationHypotheses p τ a₀) (m : Fin j) : constantCoeff (H.v m) = 0 := by
  unfold PerturbationHypotheses.v; split_ifs
  · exact H.correction_const
  · rw [map_sub, constantCoeff_C, sub_self]

lemma PerturbationHypotheses.transform_coe (H : PerturbationHypotheses p τ a₀) (f : baseAlgebra j P) : ((H.support.T f : baseAlgebra j P) : GlobalFrames.series j P) = GlobalFrames.comparison τ f := rfl

lemma PerturbationHypotheses.vector_comp (H : PerturbationHypotheses p τ a₀) (m : Fin j) :
    GlobalFrames.comparison τ (H.v m) = H.v m + if m = a₀ then C (constantCoeff (τ a₀)) else 0 := by
  unfold PerturbationHypotheses.v
  by_cases hm : m = a₀
  · rw [if_pos hm, if_pos hm, ← H.transform_coe, H.support.hT, H.correction_map, mul_one]
    show (H.h : GlobalFrames.series j P) + ((H.support.π : baseAlgebra j P) : GlobalFrames.series j P) = _
    rw [H.projection_coe]
  · simp only [hm, if_false, add_zero]
    have hz : IsBounded (H.z m 0 : GlobalFrames.series j P) := (H.z m 0).2
    rw [comp_sub H.isAdmissible (norm_nonneg _) H.lt hz (hasBoundedCoeffs_C _), comp_C, ← H.transform_coe,
      H.support.shift_of_map (H.sequence_map m 0)]

lemma PerturbationHypotheses.isLinear_vector (H : PerturbationHypotheses p τ a₀) (m c : Fin j) :
    ‖coeff (Finsupp.single c 1) (H.v m) -
      normMatrix a₀ (fun m => constantCoeff (H.z m 1 : GlobalFrames.series j P)) m c‖ ≤ ‖constantCoeff (τ a₀)‖ := by
  by_cases hm : m = a₀
  · subst hm
    have e : normMatrix m (fun m => constantCoeff (H.z m 1 : GlobalFrames.series j P)) m c = if c = m then 1 else 0 := by
      simp only [normMatrix, Matrix.of_apply, if_true, zero_mul, sub_zero]
      by_cases h : c = m
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [e]
    unfold PerturbationHypotheses.v; rw [if_pos rfl]
    exact H.isLinear_correction c
  · have e : normMatrix a₀ (fun m => constantCoeff (H.z m 1 : GlobalFrames.series j P)) m c =
        (if m = c then 1 else 0) - constantCoeff (H.z m 1 : GlobalFrames.series j P) * (if c = a₀ then 1 else 0) := by
      simp only [normMatrix, Matrix.of_apply, if_neg hm]
    have ex : coeff (Finsupp.single c 1) (X m : GlobalFrames.series j P) = if m = c then 1 else 0 := by
      rw [coeff_X]
      by_cases h : m = c
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'; exact h ((Finsupp.single_left_inj one_ne_zero).1 h').symm
    rw [e, ← ex]
    unfold PerturbationHypotheses.v; rw [if_neg hm, map_sub, coeff_C, if_neg (by simp), sub_zero]
    exact H.linear_at_zero H.isIntegral_correction H.correction_const H.isLinear_correction (xBound m) (H.z m) (H.isIntegral_sequence m) (H.sum_sequence m) c

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
