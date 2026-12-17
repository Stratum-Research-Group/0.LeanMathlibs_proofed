import Desingularization.ReductionOrder.AdmissibleSubst
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma hasIntegralCoeffs_add {f g : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f + g) :=
  hasIntegralCoeffs_of_supNorm_le_one (hasBoundedCoeffs_add (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg))
    ((supNorm_add_le (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)).trans
      (max_le (supNorm_le_one_of_hasIntegralCoeffs hf) (supNorm_le_one_of_hasIntegralCoeffs hg)))

lemma hasIntegralCoeffs_neg {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma hasIntegralCoeffs_sub {f g : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f - g) := by
  rw [sub_eq_add_neg]; exact hasIntegralCoeffs_add hf (hasIntegralCoeffs_neg hg)

lemma hasIntegralCoeffs_mul {f g : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) :=
  hasIntegralCoeffs_of_supNorm_le_one (hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg))
    ((supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)).trans
      (mul_le_one₀ (supNorm_le_one_of_hasIntegralCoeffs hf) (supNorm_nonneg _) (supNorm_le_one_of_hasIntegralCoeffs hg)))

lemma hasIntegralCoeffs_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (1 : PolydiscSeries j P) := fun I => by
  rw [coeff_one]; split_ifs <;> simp

lemma hasIntegralCoeffs_pow {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f ^ n) := by
  induction n with
  | zero => simpa using hasIntegralCoeffs_one
  | succ n ih => rw [pow_succ]; exact hasIntegralCoeffs_mul ih hf

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {a : P} (ha : ‖a‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C a : PolydiscSeries j P) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [ha]

lemma isCloseCoeffwise_iff_sub {x y : PowerSeries P} : IsCloseCoeffwise x y ↔ IsCloseCoeffwise (x - y) 0 := by
  simp [IsCloseCoeffwise]

lemma hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc {p : ℕ} {w : Fin j → PolydiscSeries j P} (hq : IsQuotientPolydisc p w) : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0 :=
  hq.1

section
variable (w : Fin j → PolydiscSeries j P) (U : Fin j → PowerSeries P) (q : ℕ) (c : ℝ)

def PowApproxByPullback : Prop := ∀ f : PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ supNorm (f ^ q - subst w g) ≤ c

open Classical in
noncomputable def chosenPowApprox (f : PolydiscSeries j P) : PolydiscSeries j P :=
  if h : ∃ g : PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ supNorm (f ^ q - subst w g) ≤ c then Classical.choose h else 0

noncomputable def lineRestriction (f : PolydiscSeries j P) : PowerSeries P := subst U (chosenPowApprox w q c f)

variable {w U q c}

lemma hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le (hr : PowApproxByPullback w q c) {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (chosenPowApprox w q c f) ∧ supNorm (f ^ q - subst w (chosenPowApprox w q c f)) ≤ c := by
  have h := hr f hf
  unfold chosenPowApprox; rw [dif_pos h]; exact Classical.choose_spec h

variable {p : ℕ} (hq : IsQuotientPolydisc p w) (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
  (hU : ∀ m, HasIntegralCoeffs (U m)) (hr : PowApproxByPullback w q c) (hc : c < 1)
include hq hU0 hU

omit hU0 hU in
lemma subst_sub_subst (a b : PolydiscSeries j P) : subst w a - subst w b = subst w (a - b) := by
  have hs := hasSubst_of_constantCoeff_eq_zero (fun m => (hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq m).2)
  simp only [← MvPowerSeries.substAlgHom_apply hs, map_sub]

lemma isCloseCoeffwise_subst_of_supNorm_subst_sub_le {a b : PolydiscSeries j P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs a) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs b) (hab : supNorm (subst w a - subst w b) ≤ c)
    (hc : c < 1) : IsCloseCoeffwise (subst U a) (subst U b) := by
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  rw [subst_sub_subst hq] at hab
  have hsm : ∀ I, ‖coeff I (a - b)‖ < 1 := fun I =>
    lt_of_le_of_lt ((norm_coeff_le_supNorm (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_sub ha hb)) I).trans
      ((supNorm_le_supNorm_subst hq (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_sub ha hb))).trans hab)) hc
  have := isCloseCoeffwise_subst_zero_of_norm_coeff_lt_one hU0 hU hsm
  have hs : HasSubst U := hasSubst_of_constantCoeff_eq_zero hU0
  rw [isCloseCoeffwise_iff_sub]
  simpa only [← MvPowerSeries.substAlgHom_apply hs, map_sub] using this

include hr in
lemma hasIntegralCoeffs_lineRestriction {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : HasIntegralCoeffs (lineRestriction w U q c f) :=
  hasIntegralCoeffs_subst_of_norm_coeff_le_one hU0 hU (hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hf).1

omit hU0 hU in
lemma subst_mul (a b : PolydiscSeries j P) : subst w (a * b) = subst w a * subst w b := by
  have hs := hasSubst_of_constantCoeff_eq_zero (fun m => (hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq m).2)
  have := map_mul (MvPowerSeries.substAlgHom (R := P) hs) a b
  rwa [MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply] at this

include hr in
lemma isCloseCoeffwise_lineRestriction_mul {f h : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) (hc : c < 1) :
    IsCloseCoeffwise (lineRestriction w U q c (f * h)) (lineRestriction w U q c f * lineRestriction w U q c h) := by
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr (hasIntegralCoeffs_mul hf hh)
  obtain ⟨i2, b2⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hf
  obtain ⟨i3, b3⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hh
  set Z := subst w (chosenPowApprox w q c (f * h))
  set a := subst w (chosenPowApprox w q c f)
  set b := subst w (chosenPowApprox w q c h)
  have iZ := hasIntegralCoeffs_subst hw i1; have ia := hasIntegralCoeffs_subst hw i2; have ib := hasIntegralCoeffs_subst hw i3
  have ifq := hasIntegralCoeffs_pow hf q; have ihq := hasIntegralCoeffs_pow hh q
  have e : Z - a * b = -((f * h) ^ q - Z) + f ^ q * (h ^ q - b) + b * (f ^ q - a) := by
    rw [mul_pow]; ring
  have B : ∀ {g : PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g → HasBoundedCoeffs g := fun h => hasBoundedCoeffs_of_hasIntegralCoeffs h
  have key : supNorm (Z - a * b) ≤ c := by
    rw [e]
    have c0 : 0 ≤ c := (supNorm_nonneg _).trans b2
    refine (supNorm_add_le ?_ ?_).trans (max_le ((supNorm_add_le ?_ ?_).trans (max_le ?_ ?_)) ?_)
    · exact hasBoundedCoeffs_add (hasBoundedCoeffs_neg (B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_mul hf hh) q) iZ)))
        (hasBoundedCoeffs_mul (B ifq) (B (hasIntegralCoeffs_sub ihq ib)))
    · exact hasBoundedCoeffs_mul (B ib) (B (hasIntegralCoeffs_sub ifq ia))
    · exact hasBoundedCoeffs_neg (B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_mul hf hh) q) iZ))
    · exact hasBoundedCoeffs_mul (B ifq) (B (hasIntegralCoeffs_sub ihq ib))
    · rw [supNorm_neg]; exact b1
    · exact (supNorm_mul_le (B ifq) (B (hasIntegralCoeffs_sub ihq ib))).trans
        (by nlinarith [supNorm_le_one_of_hasIntegralCoeffs ifq, supNorm_nonneg (f ^ q), supNorm_nonneg (h ^ q - b)])
    · exact (supNorm_mul_le (B ib) (B (hasIntegralCoeffs_sub ifq ia))).trans
        (by nlinarith [supNorm_le_one_of_hasIntegralCoeffs ib, supNorm_nonneg b, supNorm_nonneg (f ^ q - a)])
  have := isCloseCoeffwise_subst_of_supNorm_subst_sub_le hq hU0 hU i1 (hasIntegralCoeffs_mul i2 i3) (by rw [subst_mul hq]; exact key) hc
  have hs : HasSubst U := hasSubst_of_constantCoeff_eq_zero hU0
  unfold lineRestriction; simpa only [← MvPowerSeries.substAlgHom_apply hs, map_mul] using this

end

end Desingularization.NilpotentDerivations.OrderIdeals
