import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DiskRestriction
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange

section
variable {n j : ℕ}

noncomputable def highestIndex (I : Fin n →₀ ℕ) : valuationVector n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

lemma highPart_apply (I : Fin n →₀ ℕ) (m : valuationVector n j) : highestIndex I m = I m.1 := rfl

noncomputable def combination (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I

lemma combine_lowPart (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) (m : Fin j) :
    combination hj J I (Fin.castLE hj m) = J m := by
  rw [combination, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj),
    Finsupp.mapDomain_of_notMem_range, add_zero]
  rintro ⟨v, hv⟩
  have h1 := v.2
  have h2 := m.2
  rw [hv, Fin.val_castLE] at h1
  omega

lemma combine_highPart (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) (v : valuationVector n j) :
    combination hj J I v.1 = I v := by
  rw [combination, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
    Finsupp.mapDomain_of_notMem_range, zero_add]
  rintro ⟨m, hm⟩
  have h1 := v.2
  have h2 := m.2
  rw [← hm, Fin.val_castLE] at h1
  omega

lemma residue_combine (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) : restriction hj (combination hj J I) = J := by
  ext m; rw [restrict_apply, combine_lowPart]

lemma highPart_combine (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) : highestIndex (combination hj J I) = I := by
  ext m; rw [highPart_apply, combine_highPart]

lemma combine_residue_highPart (hj : j ≤ n) (K : Fin n →₀ ℕ) : combination hj (restriction hj K) (highestIndex K) = K := by
  ext m
  by_cases h : (m : ℕ) < j
  · have : m = Fin.castLE hj ⟨m, h⟩ := Fin.ext rfl
    rw [this, combine_lowPart, restrict_apply]
  · have : m = (⟨m, by omega⟩ : valuationVector n j).1 := rfl
    rw [this, combine_highPart, highPart_apply]

lemma combine_add (hj : j ≤ n) (J J' : Fin j →₀ ℕ) (I I' : valuationVector n j →₀ ℕ) :
    combination hj (J + J') (I + I') = combination hj J I + combination hj J' I' := by
  simp only [combination, Finsupp.mapDomain_add]; abel

lemma combine_zero (hj : j ≤ n) : combination hj (0 : Fin j →₀ ℕ) (0 : valuationVector n j →₀ ℕ) = 0 := by simp [combination]

lemma residue_add (hj : j ≤ n) (K K' : Fin n →₀ ℕ) : restriction hj (K + K') = restriction hj K + restriction hj K' := by
  ext m; simp [restrict_apply]

lemma highPart_add (K K' : Fin n →₀ ℕ) : highestIndex (j := j) (K + K') = highestIndex K + highestIndex K' := by
  ext m; simp [highPart_apply]

lemma combine_eq_zero (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) :
    combination hj J I = 0 ↔ J = 0 ∧ I = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← residue_combine hj J I, h]; ext; simp [restrict_apply]
    · rw [← highPart_combine hj J I, h]; ext; simp [highPart_apply]
  · rintro ⟨rfl, rfl⟩; exact combine_zero hj

lemma combine_injective (hj : j ≤ n) {J J' : Fin j →₀ ℕ} {I I' : valuationVector n j →₀ ℕ}
    (h : combination hj J I = combination hj J' I') : J = J' ∧ I = I' := by
  refine ⟨?_, ?_⟩
  · rw [← residue_combine hj J I, h, residue_combine]
  · rw [← highPart_combine hj J I, h, highPart_combine]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n)

lemma coeff_coeffMap (F : series n P) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (coordinateValuation hj F I) = coeff (combination hj J I) F := rfl

lemma coeffMap_add (f g : series n P) (I : valuationVector n j →₀ ℕ) : coordinateValuation hj (f + g) I = coordinateValuation hj f I + coordinateValuation hj g I := by
  ext J; simp [coeff_coeffMap]

lemma coeffMap_zero (I : valuationVector n j →₀ ℕ) : coordinateValuation hj (0 : series n P) I = 0 := by
  ext J; simp [coeff_coeffMap]

lemma coeffMap_one (I : valuationVector n j →₀ ℕ) : coordinateValuation hj (1 : series n P) I = if I = 0 then 1 else 0 := by
  classical
  refine MvPowerSeries.ext fun J => ?_
  rw [coeff_coeffMap, coeff_one]
  split_ifs with h1 h2 h2
  · rw [coeff_one, if_pos ((combine_eq_zero hj J I).1 h1).1]
  · exact absurd ((combine_eq_zero hj J I).1 h1).2 h2
  · rw [coeff_one, if_neg]; intro hJ; exact h1 ((combine_eq_zero hj J I).2 ⟨hJ, h2⟩)
  · simp

lemma coeffMap_mul (f g : series n P) (I : valuationVector n j →₀ ℕ) :
    coordinateValuation hj (f * g) I = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coordinateValuation hj f q.1 * coordinateValuation hj g q.2 := by
  classical
  ext J
  rw [coeff_coeffMap, map_sum, coeff_mul]
  simp_rw [coeff_mul, coeff_coeffMap]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((highestIndex x.1, highestIndex x.2), (restriction hj x.1, restriction hj x.2)))
    (fun y => (combination hj y.2.1 y.1.1, combination hj y.2.2 y.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← highPart_add, ← residue_add, hx, highPart_combine, residue_combine]; exact ⟨rfl, rfl⟩
  · intro y hy
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← combine_add, hy.1, hy.2]
  · intro x _
    simp [combine_residue_highPart]
  · intro y _
    simp [highPart_combine, residue_combine]
  · intro x _
    simp only [combine_residue_highPart]

lemma coeffMap_lift (g : series j P) (I : valuationVector n j →₀ ℕ) : coordinateValuation hj (chartLift hj g) I = if I = 0 then g else 0 := by
  classical
  ext J
  rw [coeff_coeffMap, coeff_shift]
  have hR : IsInDisk j (combination hj J I) ↔ I = 0 := by
    constructor
    · intro h
      ext v
      rw [← combine_highPart hj J I v]
      by_contra hne
      have := h v.1 (Finsupp.mem_support_iff.2 hne)
      have := v.2
      omega
    · rintro rfl
      rw [combination, Finsupp.mapDomain_zero, add_zero]; exact mem_range_map hj J
  by_cases h : I = 0
  · rw [if_pos (hR.2 h), if_pos h, residue_combine]
  · rw [if_neg (fun h' => h (hR.1 h')), if_neg h]; simp

lemma coeffMap_X_highPart (v : valuationVector n j) (I : valuationVector n j →₀ ℕ) :
    coordinateValuation hj (X v.1 : series n P) I = if I = Finsupp.single v 1 then 1 else 0 := by
  classical
  ext J
  rw [coeff_coeffMap, coeff_X]
  have hc : combination hj 0 (Finsupp.single v 1) = Finsupp.single v.1 1 := by
    simp [combination, Finsupp.mapDomain_single]
  by_cases h : combination hj J I = Finsupp.single v.1 1
  · rw [if_pos h]
    rw [← hc] at h
    obtain ⟨rfl, rfl⟩ := combine_injective hj h
    simp
  · rw [if_neg h]
    split_ifs with h2
    · subst h2
      rw [coeff_one, if_neg]
      rintro rfl; exact h hc
    · simp

lemma norm_coeff_coeffMap_le {f : series n P} (hf : IsBounded f) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    ‖coeff J (coordinateValuation hj f I)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := SeriesComposition.norm_coeff_le_supNorm hf _

lemma hasBoundedCoeffs_coeffMap {f : series n P} (hf : IsBounded f) (I : valuationVector n j →₀ ℕ) : IsBounded (coordinateValuation hj f I) :=
  ⟨_, norm_coeff_coeffMap_le hj hf I⟩

lemma supNorm_coeffMap_le {f : series n P} (hf : IsBounded f) (I : valuationVector n j →₀ ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj f I) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f :=
  SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg f) (norm_coeff_coeffMap_le hj hf I)

lemma coeff_eq_coeffMap (f : series n P) (K : Fin n →₀ ℕ) :
    coeff K f = coeff (restriction hj K) (coordinateValuation hj f (highestIndex K)) := by
  rw [coeff_coeffMap, combine_residue_highPart]

lemma supNorm_eq_iSup {f : series n P} (hf : IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f = ⨆ I : valuationVector n j →₀ ℕ, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj f I) := by
  have hb : BddAbove (Set.range fun I : valuationVector n j →₀ ℕ => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj f I)) :=
    ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f, by rintro _ ⟨I, rfl⟩; exact supNorm_coeffMap_le hj hf I⟩
  apply le_antisymm
  · refine SeriesComposition.supNorm_le (le_trans (SeriesComposition.supNorm_nonneg _) (le_ciSup hb 0)) fun K => ?_
    rw [coeff_eq_coeffMap hj f K]
    exact (SeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_coeffMap hj hf _) _).trans (le_ciSup hb _)
  · exact ciSup_le fun I => supNorm_coeffMap_le hj hf I
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
