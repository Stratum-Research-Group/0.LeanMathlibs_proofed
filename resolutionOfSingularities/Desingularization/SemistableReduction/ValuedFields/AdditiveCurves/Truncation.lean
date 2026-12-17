import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeriesComposition
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} [DecidableEq σ] {P : Type u} [NormedField P]

lemma support.add {n : ℕ} {g h : MvPowerSeries σ P} (hg : support n g) (hh : support n h) : support n (g + h) :=
  fun J hJ => by rw [map_add, hg J hJ, hh J hJ, add_zero]

lemma support.mul {n m : ℕ} {g h : MvPowerSeries σ P} (hg : support n g) (hh : support m h) :
    support (n + m) (g * h) := fun J hJ => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have : x.1.degree + x.2.degree = J.degree := by rw [← map_add, hx']
  by_cases h1 : x.1.degree < n
  · rw [hg _ h1, zero_mul]
  · rw [hh _ (by omega), mul_zero]

lemma support_one : support 0 (1 : MvPowerSeries σ P) := fun _ hJ => absurd hJ (Nat.not_lt_zero _)

lemma support.pow {n : ℕ} {g : MvPowerSeries σ P} (hg : support n g) (k : ℕ) : support (n * k) (g ^ k) := by
  induction k with
  | zero => simpa using support_one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hg

end

section
variable {j : ℕ} {P : Type u} [NormedField P]

noncomputable def box (N : ℕ) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N

noncomputable def truncate (N : ℕ) (f : GlobalFrames.series j P) : MvPolynomial (Fin j) P := trunc' P (box N) f

lemma coeff_truncate (N : ℕ) (f : GlobalFrames.series j P) (I : Fin j →₀ ℕ) :
    coeff I (truncate N f : GlobalFrames.series j P) = if I ≤ box N then coeff I f else 0 := by
  rw [MvPolynomial.coeff_coe, truncate, coeff_trunc']

lemma le_box {I : Fin j →₀ ℕ} {N : ℕ} (h : I.degree ≤ N) : I ≤ box N := by
  rw [Finsupp.le_def]; intro m
  rw [box, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact (Finsupp.le_degree m I).trans h

lemma norm_coeff_trunc_le (N : ℕ) (f : GlobalFrames.series j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (truncate N f : GlobalFrames.series j P)‖ ≤ ‖coeff I f‖ := by
  rw [coeff_truncate]; split_ifs <;> simp

lemma norm_coeff_sub_trunc_le (N : ℕ) (f : GlobalFrames.series j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (f - truncate N f : GlobalFrames.series j P)‖ ≤ ‖coeff I f‖ := by
  rw [map_sub, coeff_truncate]; split_ifs <;> simp

lemma support_sub_trunc (N : ℕ) (f : GlobalFrames.series j P) : support (N + 1) (f - truncate N f : GlobalFrames.series j P) := by
  intro I hI
  rw [map_sub, coeff_truncate, if_pos (le_box (by omega)), sub_self]

variable [IsUltrametricDist P]

lemma isBounded_trunc {f : GlobalFrames.series j P} (hf : IsBounded f) (N : ℕ) : IsBounded (truncate N f : GlobalFrames.series j P) :=
  ⟨supNorm f, fun I => (norm_coeff_trunc_le N f I).trans (norm_coeff_le_supNorm hf I)⟩

lemma hasBoundedCoeffs_sub_truncate {f : GlobalFrames.series j P} (hf : IsBounded f) (N : ℕ) : IsBounded (f - truncate N f : GlobalFrames.series j P) :=
  ⟨supNorm f, fun I => (norm_coeff_sub_trunc_le N f I).trans (norm_coeff_le_supNorm hf I)⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P}

theorem comp_mul (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : GlobalFrames.series j P} (hf : IsBounded f)
    (hg : IsBounded g) : GlobalFrames.comparison τ (f * g) = GlobalFrames.comparison τ f * GlobalFrames.comparison τ g := by
  rw [← sub_eq_zero]
  have hA := supNorm_nonneg f
  have hB := supNorm_nonneg g
  refine eq_zero_of_mem_filtration (C := supNorm f * supNorm g) (fun N => ?_) hρ0 hρ1
  set p : GlobalFrames.series j P := (truncate N f : GlobalFrames.series j P) with hp
  set q : GlobalFrames.series j P := (truncate N g : GlobalFrames.series j P) with hq
  set r := f - p with hr
  set s := g - q with hs
  have hpB : IsBounded p := isBounded_trunc hf N
  have hqB : IsBounded q := isBounded_trunc hg N
  have hrB : IsBounded r := hasBoundedCoeffs_sub_truncate hf N
  have hsB : IsBounded s := hasBoundedCoeffs_sub_truncate hg N
  have hR : f * g = p * q + (p * s + r * g) := by simp only [hr, hs]; ring
  have hRB : IsBounded (p * s + r * g) := hasBoundedCoeffs_add (hasBoundedCoeffs_mul hpB hsB) (hasBoundedCoeffs_mul hrB hg)
  have hRs : support (N + 1) (p * s + r * g) :=
    ((support_sub_trunc N g).mul_left p).add (by rw [mul_comm]; exact (support_sub_trunc N f).mul_left g)
  have hRb : ∀ J, ‖coeff J (p * s + r * g)‖ ≤ supNorm f * supNorm g := fun J => by
    rw [map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact norm_coeff_mul_le hA hB (fun I => (norm_coeff_trunc_le N f I).trans (norm_coeff_le_supNorm hf I))
        (fun I => (norm_coeff_sub_trunc_le N g I).trans (norm_coeff_le_supNorm hg I)) J
    · exact norm_coeff_mul_le hA hB (fun I => (norm_coeff_sub_trunc_le N f I).trans (norm_coeff_le_supNorm hf I))
        (norm_coeff_le_supNorm hg) J
  have e1 : GlobalFrames.comparison τ (f * g) = GlobalFrames.comparison τ (p * q) + GlobalFrames.comparison τ (p * s + r * g) := by
    rw [hR, comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_mul hpB hqB) hRB]
  have e2 : GlobalFrames.comparison τ (p * q) = GlobalFrames.comparison τ p * GlobalFrames.comparison τ q := by
    rw [hp, hq, ← MvPolynomial.coe_mul, comp_coe, comp_coe, comp_coe, map_mul]
  have e3 : GlobalFrames.comparison τ f = GlobalFrames.comparison τ p + GlobalFrames.comparison τ r := by
    rw [← comp_add hτ hρ0 hρ1 hpB hrB, hr, add_sub_cancel]
  have e4 : GlobalFrames.comparison τ g = GlobalFrames.comparison τ q + GlobalFrames.comparison τ s := by
    rw [← comp_add hτ hρ0 hρ1 hqB hsB, hs, add_sub_cancel]
  have key : GlobalFrames.comparison τ (f * g) - GlobalFrames.comparison τ f * GlobalFrames.comparison τ g =
      GlobalFrames.comparison τ (p * s + r * g) - (GlobalFrames.comparison τ p * GlobalFrames.comparison τ s + GlobalFrames.comparison τ r * GlobalFrames.comparison τ g) := by
    rw [e1, e2, e3, e4]; ring
  rw [key]
  have f1 : filtration ρ (supNorm f * supNorm g) (N + 1) (GlobalFrames.comparison τ (p * s + r * g)) :=
    mem_filtration_comp hτ hρ0 hρ1.le (mul_nonneg hA hB) (mem_filtration_of_support hRb hRs hρ0)
  have f2 : filtration ρ (supNorm f * supNorm g) (0 + (N + 1)) (GlobalFrames.comparison τ p * GlobalFrames.comparison τ s) :=
    (mem_filtration_comp hτ hρ0 hρ1.le hA (mem_filtration_of_hasBoundedCoeffs fun I => (norm_coeff_trunc_le N f I).trans (norm_coeff_le_supNorm hf I))).mul
      (mem_filtration_comp hτ hρ0 hρ1.le hB (mem_filtration_of_support (fun I => (norm_coeff_sub_trunc_le N g I).trans
        (norm_coeff_le_supNorm hg I)) (support_sub_trunc N g) hρ0)) hρ0 hρ1.le hA hB
  have f3 : filtration ρ (supNorm f * supNorm g) ((N + 1) + 0) (GlobalFrames.comparison τ r * GlobalFrames.comparison τ g) :=
    (mem_filtration_comp hτ hρ0 hρ1.le hA (mem_filtration_of_support (fun I => (norm_coeff_sub_trunc_le N f I).trans
        (norm_coeff_le_supNorm hf I)) (support_sub_trunc N f) hρ0)).mul
      (mem_filtration_comp hτ hρ0 hρ1.le hB (mem_filtration_of_hasBoundedCoeffs (norm_coeff_le_supNorm hg))) hρ0 hρ1.le hA hB
  rw [Nat.zero_add] at f2
  rw [Nat.add_zero] at f3
  exact (f1.sub (f2.add f3)).mono_index hρ0 hρ1.le (mul_nonneg hA hB) (Nat.le_succ N)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
