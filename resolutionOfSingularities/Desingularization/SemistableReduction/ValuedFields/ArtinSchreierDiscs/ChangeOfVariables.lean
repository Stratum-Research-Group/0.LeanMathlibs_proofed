import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SupNormSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma isIntegral_add {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f + g) :=
  isIntegral_of_sup_norm_le (hasBoundedCoeffs_add (hasBoundedCoeffs_of_isIntegral hf) (hasBoundedCoeffs_of_isIntegral hg))
    ((supNorm_add_le (hasBoundedCoeffs_of_isIntegral hf) (hasBoundedCoeffs_of_isIntegral hg)).trans
      (max_le (supNorm_le_one_of_isIntegral hf) (supNorm_le_one_of_isIntegral hg)))

lemma isIntegral_neg {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma isIntegral_sub {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f - g) := by
  rw [sub_eq_add_neg]; exact isIntegral_add hf (isIntegral_neg hg)

lemma isIntegral_mul {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f * g) :=
  isIntegral_of_sup_norm_le (hasBoundedCoeffs_mul (hasBoundedCoeffs_of_isIntegral hf) (hasBoundedCoeffs_of_isIntegral hg))
    ((supNorm_mul_le (hasBoundedCoeffs_of_isIntegral hf) (hasBoundedCoeffs_of_isIntegral hg)).trans
      (mul_le_one₀ (supNorm_le_one_of_isIntegral hf) (supNorm_nonneg _) (supNorm_le_one_of_isIntegral hg)))

lemma isIntegral_one : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (1 : series j P) := fun I => by
  rw [coeff_one]; split_ifs <;> simp

lemma isIntegral_pow {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (n : ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f ^ n) := by
  induction n with
  | zero => simpa using isIntegral_one
  | succ n ih => rw [pow_succ]; exact isIntegral_mul ih hf

lemma isIntegral_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma isIntegral_C {a : P} (ha : ‖a‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C a : series j P) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [ha]

lemma normalized_iff_sub {x y : PowerSeries P} : normalizedRadius x y ↔ normalizedRadius (x - y) 0 := by
  simp [normalizedRadius]

lemma hasWeight_of {p : ℕ} {w : Fin j → series j P} (hq : IsQuotient p w) : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0 :=
  hq.1

section
variable (w : Fin j → series j P) (U : Fin j → PowerSeries P) (q : ℕ) (c : ℝ)

def radius : Prop := ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ q - subst w g) ≤ c

open Classical in
noncomputable def generatingFunction (f : series j P) : series j P :=
  if h : ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ q - subst w g) ≤ c then Classical.choose h else 0

noncomputable def psi (f : series j P) : PowerSeries P := subst U (generatingFunction w q c f)

variable {w U q c}

lemma factorization_spec (hr : radius w q c) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (generatingFunction w q c f) ∧ supNorm (f ^ q - subst w (generatingFunction w q c f)) ≤ c := by
  have h := hr f hf
  unfold generatingFunction; rw [dif_pos h]; exact Classical.choose_spec h

variable {p : ℕ} (hq : IsQuotient p w) (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
  (hU : ∀ m, IsIntegralPolynomial (U m)) (hr : radius w q c) (hc : c < 1)
include hq hU0 hU

omit hU0 hU in
lemma subst_sub (a b : series j P) : subst w a - subst w b = subst w (a - b) := by
  have hs := hasSubst_C (fun m => (hasWeight_of hq m).2)
  simp only [← substAlgHom_apply hs, map_sub]

lemma exists_close_approximation {a b : series j P} (ha : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral a) (hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral b) (hab : supNorm (subst w a - subst w b) ≤ c)
    (hc : c < 1) : normalizedRadius (subst U a) (subst U b) := by
  have hw := hasWeight_of hq
  rw [subst_sub hq] at hab
  have hsm : ∀ I, ‖coeff I (a - b)‖ < 1 := fun I =>
    lt_of_le_of_lt ((norm_coeff_le_supNorm (hasBoundedCoeffs_of_isIntegral (isIntegral_sub ha hb)) I).trans
      ((supNorm_le_supNorm_subst hq (hasBoundedCoeffs_of_isIntegral (isIntegral_sub ha hb))).trans hab)) hc
  have := rel_subst_zero hU0 hU hsm
  have hs : HasSubst U := hasSubst_C hU0
  rw [normalized_iff_sub]
  simpa only [← substAlgHom_apply hs, map_sub] using this

include hr in
lemma isIntegral_changeOfVariables {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsIntegralPolynomial (psi w U q c f) :=
  isIntegralSeries_subst hU0 hU (factorization_spec hr hf).1

omit hU0 hU in
lemma subst_mul (a b : series j P) : subst w (a * b) = subst w a * subst w b := by
  have hs := hasSubst_C (fun m => (hasWeight_of hq m).2)
  have := map_mul (substAlgHom (R := P) hs) a b
  rwa [substAlgHom_apply, substAlgHom_apply, substAlgHom_apply] at this

include hr in
lemma changeOfVariables_mul {f h : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral h) (hc : c < 1) :
    normalizedRadius (psi w U q c (f * h)) (psi w U q c f * psi w U q c h) := by
  have hw := hasWeight_of hq
  obtain ⟨i1, b1⟩ := factorization_spec hr (isIntegral_mul hf hh)
  obtain ⟨i2, b2⟩ := factorization_spec hr hf
  obtain ⟨i3, b3⟩ := factorization_spec hr hh
  set Z := subst w (generatingFunction w q c (f * h))
  set a := subst w (generatingFunction w q c f)
  set b := subst w (generatingFunction w q c h)
  have iZ := isIntegral_subst hw i1; have ia := isIntegral_subst hw i2; have ib := isIntegral_subst hw i3
  have ifq := isIntegral_pow hf q; have ihq := isIntegral_pow hh q
  have e : Z - a * b = -((f * h) ^ q - Z) + f ^ q * (h ^ q - b) + b * (f ^ q - a) := by
    rw [mul_pow]; ring
  have B : ∀ {g : series j P}, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g → IsBounded g := fun h => hasBoundedCoeffs_of_isIntegral h
  have key : supNorm (Z - a * b) ≤ c := by
    rw [e]
    have c0 : 0 ≤ c := (supNorm_nonneg _).trans b2
    refine (supNorm_add_le ?_ ?_).trans (max_le ((supNorm_add_le ?_ ?_).trans (max_le ?_ ?_)) ?_)
    · exact hasBoundedCoeffs_add (hasBoundedCoeffs_neg (B (isIntegral_sub (isIntegral_pow (isIntegral_mul hf hh) q) iZ)))
        (hasBoundedCoeffs_mul (B ifq) (B (isIntegral_sub ihq ib)))
    · exact hasBoundedCoeffs_mul (B ib) (B (isIntegral_sub ifq ia))
    · exact hasBoundedCoeffs_neg (B (isIntegral_sub (isIntegral_pow (isIntegral_mul hf hh) q) iZ))
    · exact hasBoundedCoeffs_mul (B ifq) (B (isIntegral_sub ihq ib))
    · rw [supNorm_neg]; exact b1
    · exact (supNorm_mul_le (B ifq) (B (isIntegral_sub ihq ib))).trans
        (by nlinarith [supNorm_le_one_of_isIntegral ifq, supNorm_nonneg (f ^ q), supNorm_nonneg (h ^ q - b)])
    · exact (supNorm_mul_le (B ib) (B (isIntegral_sub ifq ia))).trans
        (by nlinarith [supNorm_le_one_of_isIntegral ib, supNorm_nonneg b, supNorm_nonneg (f ^ q - a)])
  have := exists_close_approximation hq hU0 hU i1 (isIntegral_mul i2 i3) (by rw [subst_mul hq]; exact key) hc
  have hs : HasSubst U := hasSubst_C hU0
  unfold psi; simpa only [← substAlgHom_apply hs, map_mul] using this

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
