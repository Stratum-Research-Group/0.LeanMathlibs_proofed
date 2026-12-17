import Desingularization.CompleteValuedFields.GaussField

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {E : Type u} [NormedField E]

lemma hasBoundedCoeffs_iff_bddAbove (f : MvPowerSeries σ E) :
    HasBoundedCoeffs f ↔ BddAbove (Set.range fun I => ‖coeff I f‖) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, by rintro _ ⟨I, rfl⟩; exact hC I⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, fun I => hC ⟨I, rfl⟩⟩

lemma norm_coeff_le_supNorm {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (I : σ →₀ ℕ) : ‖coeff I f‖ ≤ supNorm f :=
  le_ciSup ((hasBoundedCoeffs_iff_bddAbove f).1 hf) I

lemma supNorm_nonneg (f : MvPowerSeries σ E) : 0 ≤ supNorm f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma supNorm_le {f : MvPowerSeries σ E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ I, ‖coeff I f‖ ≤ C) :
    supNorm f ≤ C := Real.iSup_le h hC

lemma hasBoundedCoeffs_of_norm_coeff_le {f : MvPowerSeries σ E} {C : ℝ} (h : ∀ I, ‖coeff I f‖ ≤ C) : HasBoundedCoeffs f := ⟨C, h⟩

lemma exists_lt_norm_coeff_of_lt_supNorm {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) {c : ℝ} (hc : c < supNorm f) :
    ∃ I, c < ‖coeff I f‖ := exists_lt_of_lt_ciSup hc

lemma supNorm_zero : supNorm (0 : MvPowerSeries σ E) = 0 :=
  le_antisymm (supNorm_le le_rfl (by simp)) (supNorm_nonneg _)

lemma eq_zero_of_supNorm_eq_zero {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (h : supNorm f = 0) : f = 0 := by
  ext I
  have := norm_coeff_le_supNorm hf I
  rw [h] at this
  simpa using le_antisymm this (norm_nonneg _)

lemma supNorm_eq_zero_iff {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) : supNorm f = 0 ↔ f = 0 :=
  ⟨eq_zero_of_supNorm_eq_zero hf, fun h => h ▸ supNorm_zero⟩

lemma supNorm_pos {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (h : f ≠ 0) : 0 < supNorm f :=
  lt_of_le_of_ne (supNorm_nonneg _) fun h' => h (eq_zero_of_supNorm_eq_zero hf h'.symm)

lemma hasBoundedCoeffs_zero : HasBoundedCoeffs (0 : MvPowerSeries σ E) := ⟨0, by simp⟩

lemma hasBoundedCoeffs_C (a : E) : HasBoundedCoeffs (C a : MvPowerSeries σ E) := by
  classical
  refine ⟨‖a‖, fun I => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp

lemma hasBoundedCoeffs_one : HasBoundedCoeffs (1 : MvPowerSeries σ E) := by simpa using hasBoundedCoeffs_C (σ := σ) (1 : E)

lemma hasBoundedCoeffs_X (m : σ) : HasBoundedCoeffs (X m : MvPowerSeries σ E) := by
  classical
  refine ⟨1, fun I => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp

lemma hasBoundedCoeffs_neg {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) : HasBoundedCoeffs (-f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by simpa using hC I⟩

lemma supNorm_neg (f : MvPowerSeries σ E) : supNorm (-f) = supNorm f := by
  simp [supNorm]

lemma supNorm_C (a : E) : supNorm (C a : MvPowerSeries σ E) = ‖a‖ := by
  classical
  apply le_antisymm (supNorm_le (norm_nonneg _) (fun I => by rw [coeff_C]; split_ifs <;> simp))
  simpa using norm_coeff_le_supNorm (hasBoundedCoeffs_C (σ := σ) a) 0

lemma supNorm_one : supNorm (1 : MvPowerSeries σ E) = 1 := by simpa using supNorm_C (σ := σ) (1 : E)

lemma supNorm_X (m : σ) : supNorm (X m : MvPowerSeries σ E) = 1 := by
  classical
  apply le_antisymm (supNorm_le zero_le_one (fun I => by rw [coeff_X]; split_ifs <;> simp))
  simpa [coeff_X] using norm_coeff_le_supNorm (hasBoundedCoeffs_X (E := E) m) (Finsupp.single m 1)

lemma hasBoundedCoeffs_smul (a : E) {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) : HasBoundedCoeffs (a • f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨‖a‖ * C, fun I => by
    rw [coeff_smul, norm_mul]; exact mul_le_mul_of_nonneg_left (hC I) (norm_nonneg _)⟩

lemma supNorm_smul (a : E) {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) : supNorm (a • f) = ‖a‖ * supNorm f := by
  apply le_antisymm
  · exact supNorm_le (mul_nonneg (norm_nonneg _) (supNorm_nonneg _)) fun I => by
      rw [coeff_smul, norm_mul]; exact mul_le_mul_of_nonneg_left (norm_coeff_le_supNorm hf I) (norm_nonneg _)
  · rcases eq_or_ne a 0 with rfl | ha
    · simp [supNorm_nonneg]
    · rw [← le_div_iff₀' (norm_pos_iff.2 ha)]
      exact supNorm_le (div_nonneg (supNorm_nonneg _) (norm_nonneg _)) fun I => by
        rw [le_div_iff₀' (norm_pos_iff.2 ha), ← norm_mul, ← coeff_smul]
        exact norm_coeff_le_supNorm (hasBoundedCoeffs_smul a hf) I

variable [IsUltrametricDist E]

lemma hasBoundedCoeffs_add {f g : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) : HasBoundedCoeffs (f + g) :=
  ⟨max (supNorm f) (supNorm g), fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (norm_coeff_le_supNorm hf I) (norm_coeff_le_supNorm hg I))⟩

lemma supNorm_add_le {f g : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) :
    supNorm (f + g) ≤ max (supNorm f) (supNorm g) :=
  supNorm_le (le_max_of_le_left (supNorm_nonneg _)) fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (norm_coeff_le_supNorm hf I) (norm_coeff_le_supNorm hg I))

lemma hasBoundedCoeffs_sub {f g : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) : HasBoundedCoeffs (f - g) := by
  rw [sub_eq_add_neg]
  exact hasBoundedCoeffs_add hf (hasBoundedCoeffs_neg hg)

lemma supNorm_sub_le {f g : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) :
    supNorm (f - g) ≤ max (supNorm f) (supNorm g) := by
  rw [sub_eq_add_neg, ← supNorm_neg g]
  exact supNorm_add_le hf (hasBoundedCoeffs_neg hg)

lemma hasBoundedCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ E) (h : ∀ i ∈ s, HasBoundedCoeffs (f i)) :
    HasBoundedCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBoundedCoeffs_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasBoundedCoeffs_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_coeff_mul_le [DecidableEq σ] {f g : MvPowerSeries σ E} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ I, ‖coeff I f‖ ≤ A) (hg : ∀ I, ‖coeff I g‖ ≤ B) (I : σ →₀ ℕ) :
    ‖coeff I (f * g)‖ ≤ A * B := by
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun x _ => by
    rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hA

lemma hasBoundedCoeffs_mul {f g : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) : HasBoundedCoeffs (f * g) := by
  classical
  exact ⟨_, norm_coeff_mul_le (supNorm_nonneg f) (supNorm_nonneg g) (norm_coeff_le_supNorm hf) (norm_coeff_le_supNorm hg)⟩

lemma supNorm_mul_le {f g : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) :
    supNorm (f * g) ≤ supNorm f * supNorm g := by
  classical
  exact supNorm_le (mul_nonneg (supNorm_nonneg _) (supNorm_nonneg _))
    (norm_coeff_mul_le (supNorm_nonneg f) (supNorm_nonneg g) (norm_coeff_le_supNorm hf) (norm_coeff_le_supNorm hg))

lemma hasBoundedCoeffs_pow {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (n : ℕ) : HasBoundedCoeffs (f ^ n) := by
  induction n with
  | zero => simpa using hasBoundedCoeffs_one
  | succ n ih =>
    rw [pow_succ]
    exact hasBoundedCoeffs_mul ih hf

lemma hasBoundedCoeffs_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ E) (h : ∀ i ∈ s, HasBoundedCoeffs (f i)) :
    HasBoundedCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBoundedCoeffs_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasBoundedCoeffs_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
