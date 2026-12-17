import Desingularization.CompleteValuedFields.AdmissibleSubst

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [DecidableEq σ] {P : Type u} [NormedField P]

lemma HasOrderAtLeast.add {n : ℕ} {g h : MvPowerSeries σ P} (hg : HasOrderAtLeast n g) (hh : HasOrderAtLeast n h) : HasOrderAtLeast n (g + h) :=
  fun J hJ => by rw [map_add, hg J hJ, hh J hJ, add_zero]

lemma HasOrderAtLeast.mul {n m : ℕ} {g h : MvPowerSeries σ P} (hg : HasOrderAtLeast n g) (hh : HasOrderAtLeast m h) :
    HasOrderAtLeast (n + m) (g * h) := fun J hJ => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have : x.1.degree + x.2.degree = J.degree := by rw [← map_add, hx']
  by_cases h1 : x.1.degree < n
  · rw [hg _ h1, zero_mul]
  · rw [hh _ (by omega), mul_zero]

lemma hasOrderAtLeast_zero_one : HasOrderAtLeast 0 (1 : MvPowerSeries σ P) := fun _ hJ => absurd hJ (Nat.not_lt_zero _)

lemma HasOrderAtLeast.pow {n : ℕ} {g : MvPowerSeries σ P} (hg : HasOrderAtLeast n g) (k : ℕ) : HasOrderAtLeast (n * k) (g ^ k) := by
  induction k with
  | zero => simpa using hasOrderAtLeast_zero_one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hg

end

section
variable {j : ℕ} {P : Type u} [NormedField P]

noncomputable def boxExponent (N : ℕ) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N

noncomputable def truncBox (N : ℕ) (f : Polydisc.PolydiscSeries j P) : MvPolynomial (Fin j) P := trunc' P (boxExponent N) f

lemma coeff_truncBox (N : ℕ) (f : Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff I (truncBox N f : Polydisc.PolydiscSeries j P) = if I ≤ boxExponent N then coeff I f else 0 := by
  rw [MvPolynomial.coeff_coe, truncBox, coeff_trunc']

lemma le_boxExponent_of_degree_le {I : Fin j →₀ ℕ} {N : ℕ} (h : I.degree ≤ N) : I ≤ boxExponent N := by
  rw [Finsupp.le_def]; intro m
  rw [boxExponent, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact (Finsupp.le_degree m I).trans h

lemma norm_coeff_truncBox_le (N : ℕ) (f : Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (truncBox N f : Polydisc.PolydiscSeries j P)‖ ≤ ‖coeff I f‖ := by
  rw [coeff_truncBox]; split_ifs <;> simp

lemma norm_coeff_sub_truncBox_le (N : ℕ) (f : Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (f - truncBox N f : Polydisc.PolydiscSeries j P)‖ ≤ ‖coeff I f‖ := by
  rw [map_sub, coeff_truncBox]; split_ifs <;> simp

lemma hasOrderAtLeast_sub_truncBox (N : ℕ) (f : Polydisc.PolydiscSeries j P) : HasOrderAtLeast (N + 1) (f - truncBox N f : Polydisc.PolydiscSeries j P) := by
  intro I hI
  rw [map_sub, coeff_truncBox, if_pos (le_boxExponent_of_degree_le (by omega)), sub_self]

variable [IsUltrametricDist P]

lemma hasBoundedCoeffs_truncBox {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) (N : ℕ) : HasBoundedCoeffs (truncBox N f : Polydisc.PolydiscSeries j P) :=
  ⟨supNorm f, fun I => (norm_coeff_truncBox_le N f I).trans (norm_coeff_le_supNorm hf I)⟩

lemma hasBoundedCoeffs_sub_truncBox {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) (N : ℕ) : HasBoundedCoeffs (f - truncBox N f : Polydisc.PolydiscSeries j P) :=
  ⟨supNorm f, fun I => (norm_coeff_sub_truncBox_le N f I).trans (norm_coeff_le_supNorm hf I)⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ρ : ℝ} {τ : Fin j → Polydisc.PolydiscSeries j P}

theorem comp_mul (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f)
    (hg : HasBoundedCoeffs g) : Polydisc.comp τ (f * g) = Polydisc.comp τ f * Polydisc.comp τ g := by
  rw [← sub_eq_zero]
  have hA := supNorm_nonneg f
  have hB := supNorm_nonneg g
  refine eq_zero_of_forall_isCoeffBoundedPow (C := supNorm f * supNorm g) (fun N => ?_) hρ0 hρ1
  set p : Polydisc.PolydiscSeries j P := (truncBox N f : Polydisc.PolydiscSeries j P) with hp
  set q : Polydisc.PolydiscSeries j P := (truncBox N g : Polydisc.PolydiscSeries j P) with hq
  set r := f - p with hr
  set s := g - q with hs
  have hpB : HasBoundedCoeffs p := hasBoundedCoeffs_truncBox hf N
  have hqB : HasBoundedCoeffs q := hasBoundedCoeffs_truncBox hg N
  have hrB : HasBoundedCoeffs r := hasBoundedCoeffs_sub_truncBox hf N
  have hsB : HasBoundedCoeffs s := hasBoundedCoeffs_sub_truncBox hg N
  have hR : f * g = p * q + (p * s + r * g) := by simp only [hr, hs]; ring
  have hRB : HasBoundedCoeffs (p * s + r * g) := hasBoundedCoeffs_add (hasBoundedCoeffs_mul hpB hsB) (hasBoundedCoeffs_mul hrB hg)
  have hRs : HasOrderAtLeast (N + 1) (p * s + r * g) :=
    ((hasOrderAtLeast_sub_truncBox N g).mul_left p).add (by rw [mul_comm]; exact (hasOrderAtLeast_sub_truncBox N f).mul_left g)
  have hRb : ∀ J, ‖coeff J (p * s + r * g)‖ ≤ supNorm f * supNorm g := fun J => by
    rw [map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact norm_coeff_mul_le hA hB (fun I => (norm_coeff_truncBox_le N f I).trans (norm_coeff_le_supNorm hf I))
        (fun I => (norm_coeff_sub_truncBox_le N g I).trans (norm_coeff_le_supNorm hg I)) J
    · exact norm_coeff_mul_le hA hB (fun I => (norm_coeff_sub_truncBox_le N f I).trans (norm_coeff_le_supNorm hf I))
        (norm_coeff_le_supNorm hg) J
  have e1 : Polydisc.comp τ (f * g) = Polydisc.comp τ (p * q) + Polydisc.comp τ (p * s + r * g) := by
    rw [hR, comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_mul hpB hqB) hRB]
  have e2 : Polydisc.comp τ (p * q) = Polydisc.comp τ p * Polydisc.comp τ q := by
    rw [hp, hq, ← MvPolynomial.coe_mul, comp_coe, comp_coe, comp_coe, map_mul]
  have e3 : Polydisc.comp τ f = Polydisc.comp τ p + Polydisc.comp τ r := by
    rw [← comp_add hτ hρ0 hρ1 hpB hrB, hr, add_sub_cancel]
  have e4 : Polydisc.comp τ g = Polydisc.comp τ q + Polydisc.comp τ s := by
    rw [← comp_add hτ hρ0 hρ1 hqB hsB, hs, add_sub_cancel]
  have key : Polydisc.comp τ (f * g) - Polydisc.comp τ f * Polydisc.comp τ g =
      Polydisc.comp τ (p * s + r * g) - (Polydisc.comp τ p * Polydisc.comp τ s + Polydisc.comp τ r * Polydisc.comp τ g) := by
    rw [e1, e2, e3, e4]; ring
  rw [key]
  have f1 : IsCoeffBoundedPow ρ (supNorm f * supNorm g) (N + 1) (Polydisc.comp τ (p * s + r * g)) :=
    isCoeffBoundedPow_comp hτ hρ0 hρ1.le (mul_nonneg hA hB) (isCoeffBoundedPow_of_hasOrderAtLeast hRb hRs hρ0)
  have f2 : IsCoeffBoundedPow ρ (supNorm f * supNorm g) (0 + (N + 1)) (Polydisc.comp τ p * Polydisc.comp τ s) :=
    (isCoeffBoundedPow_comp hτ hρ0 hρ1.le hA (isCoeffBoundedPow_exponent_zero_of_norm_coeff_le fun I => (norm_coeff_truncBox_le N f I).trans (norm_coeff_le_supNorm hf I))).mul
      (isCoeffBoundedPow_comp hτ hρ0 hρ1.le hB (isCoeffBoundedPow_of_hasOrderAtLeast (fun I => (norm_coeff_sub_truncBox_le N g I).trans
        (norm_coeff_le_supNorm hg I)) (hasOrderAtLeast_sub_truncBox N g) hρ0)) hρ0 hρ1.le hA hB
  have f3 : IsCoeffBoundedPow ρ (supNorm f * supNorm g) ((N + 1) + 0) (Polydisc.comp τ r * Polydisc.comp τ g) :=
    (isCoeffBoundedPow_comp hτ hρ0 hρ1.le hA (isCoeffBoundedPow_of_hasOrderAtLeast (fun I => (norm_coeff_sub_truncBox_le N f I).trans
        (norm_coeff_le_supNorm hf I)) (hasOrderAtLeast_sub_truncBox N f) hρ0)).mul
      (isCoeffBoundedPow_comp hτ hρ0 hρ1.le hB (isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (norm_coeff_le_supNorm hg))) hρ0 hρ1.le hA hB
  rw [Nat.zero_add] at f2
  rw [Nat.add_zero] at f3
  exact (f1.sub (f2.add f3)).antitone_exponent hρ0 hρ1.le (mul_nonneg hA hB) (Nat.le_succ N)

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
