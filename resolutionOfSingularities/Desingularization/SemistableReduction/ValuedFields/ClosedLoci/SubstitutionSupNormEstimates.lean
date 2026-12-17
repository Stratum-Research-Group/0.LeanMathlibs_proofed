import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleAutomorphisms
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_le_one_of_isIntegral {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : supNorm f ≤ 1 := supNorm_le zero_le_one hf

lemma supNorm_mul_sub_le {x x' y y' : series j P} (hx' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral x') (hy : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral y) {s : ℝ} (hs : 0 ≤ s)
    (hxb : IsBounded (x - x')) (hyb : IsBounded (y - y')) (h1 : supNorm (x - x') ≤ s) (h2 : supNorm (y - y') ≤ s) :
    supNorm (x * y - x' * y') ≤ s := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (supNorm_add_le (hasBoundedCoeffs_mul hxb (isBounded_of_isIntegral hy)) (hasBoundedCoeffs_mul (isBounded_of_isIntegral hx') hyb)).trans
    (max_le ?_ ?_)
  · exact (supNorm_mul_le hxb (isBounded_of_isIntegral hy)).trans (by
      nlinarith [supNorm_le_one_of_isIntegral hy, supNorm_nonneg (x - x'), supNorm_nonneg y])
  · exact (supNorm_mul_le (isBounded_of_isIntegral hx') hyb).trans (by
      nlinarith [supNorm_le_one_of_isIntegral hx', supNorm_nonneg (y - y'), supNorm_nonneg x'])

lemma isIntegral_monomialSubst {A : Fin j → series j P} (hA : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (A m)) (I : Fin j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (monomialSet A I) := by
  show monomialSet A I ∈ integralSubring j P
  rw [monomialSet, Finsupp.prod]
  exact Subring.prod_mem _ fun m _ => Subring.pow_mem _ (hA m) _

lemma isIntegral_pow {x : series j P} (hx : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral x) (n : ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (x ^ n) :=
  show x ^ n ∈ integralSubring j P from Subring.pow_mem _ hx _

lemma supNorm_pow_sub_le {x x' : series j P} (hx : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral x) (hx' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral x') {s : ℝ} (hs : 0 ≤ s)
    (h : supNorm (x - x') ≤ s) (n : ℕ) : IsBounded (x ^ n - x' ^ n) ∧ supNorm (x ^ n - x' ^ n) ≤ s := by
  induction n with
  | zero => simp only [pow_zero, sub_self]; exact ⟨hasBoundedCoeffs_zero, by rw [supNorm_zero]; exact hs⟩
  | succ n ih =>
    have hb : IsBounded (x - x') := hasBoundedCoeffs_sub (isBounded_of_isIntegral hx) (isBounded_of_isIntegral hx')
    refine ⟨hasBoundedCoeffs_sub (isBounded_of_isIntegral (isIntegral_pow hx _)) (isBounded_of_isIntegral (isIntegral_pow hx' _)), ?_⟩
    rw [pow_succ, pow_succ]
    exact supNorm_mul_sub_le (isIntegral_pow hx' n) hx hs ih.1 hb ih.2 h

lemma supNorm_monomialSubst_sub_le {A A' : Fin j → series j P} (hA : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (A m)) (hA' : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (A' m))
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ m, supNorm (A m - A' m) ≤ s) (I : Fin j →₀ ℕ) :
    supNorm (monomialSet A I - monomialSet A' I) ≤ s := by
  induction I using Finsupp.induction with
  | zero => simp [monomialSum_zero, supNorm_zero, hs]
  | single_add m n I _ _ ih =>
    rw [monomialSum_add, monomialSum_add]
    have e1 : ∀ B : Fin j → series j P, monomialSet B (Finsupp.single m n) = B m ^ n := fun B => by
      simp [monomialSet]
    rw [e1, e1]
    have hb := hasBoundedCoeffs_sub (isBounded_of_isIntegral (isIntegral_monomialSubst hA I)) (isBounded_of_isIntegral (isIntegral_monomialSubst hA' I))
    have hp := supNorm_pow_sub_le (hA m) (hA' m) hs (h m) n
    exact supNorm_mul_sub_le (isIntegral_pow (hA' m) n) (isIntegral_monomialSubst hA I) hs hp.1 hb hp.2 ih

variable [CompleteSpace P] {r : ℝ}

theorem supNorm_comp_sub_le {A A' : Fin j → series j P} (hA : IsAdmissible r A) (hA' : IsAdmissible r A') (hr0 : 0 ≤ r)
    (hr1 : r < 1) {s : ℝ} (hs : 0 ≤ s) (h : ∀ m, supNorm (A m - A' m) ≤ s) {f : series j P}
    (hf : IsBounded f) : supNorm (comparison A f - comparison A' f) ≤ s * supNorm f := by
  refine supNorm_le (mul_nonneg hs (supNorm_nonneg f)) fun J => ?_
  rw [map_sub, coeff_comp, coeff_comp, ← (summable_comp hA hr0 hr1 hf J).tsum_sub
    (summable_comp hA' hr0 hr1 hf J)]
  refine norm_tsum_le_of_le (mul_nonneg hs (supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm s]
  refine mul_le_mul (norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (supNorm_nonneg f)
  have hb := hasBoundedCoeffs_sub (isBounded_of_isIntegral (isIntegral_monomialSubst (fun m => (hA m).1) I))
    (isBounded_of_isIntegral (isIntegral_monomialSubst (fun m => (hA' m).1) I))
  rw [← map_sub]
  exact (norm_coeff_le_supNorm hb J).trans
    (supNorm_monomialSubst_sub_le (fun m => (hA m).1) (fun m => (hA' m).1) hs h I)

lemma constantCoeff_comp {A : Fin j → series j P} (hA : IsAdmissible r A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison A f) = evalAt (fun m => constantCoeff (A m)) f := by
  have h := evalAt_comp hA hr0 hr1 (a := 0) (fun m => by simpa using hr0) hf
  rw [evalAt_zero] at h
  rw [h]
  congr 1; funext m; exact evalAt_zero _

lemma comp_sub {A : Fin j → series j P} (hA : IsAdmissible r A) (hr0 : 0 ≤ r) (hr1 : r < 1) {f g : series j P}
    (hf : IsBounded f) (hg : IsBounded g) : comparison A (f - g) = comparison A f - comparison A g := by
  have := comp_add hA hr0 hr1 (hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
