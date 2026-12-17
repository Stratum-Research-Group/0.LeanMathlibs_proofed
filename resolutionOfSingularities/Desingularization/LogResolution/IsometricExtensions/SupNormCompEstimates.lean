import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismAdmissible
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma supNorm_mul_sub_mul_le {x x' y y' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x') (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs y) {s : ℝ} (hs : 0 ≤ s)
    (hxb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x - x')) (hyb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (y - y')) (h1 : Desingularization.NonarchimedeanAnalysis.supNorm (x - x') ≤ s) (h2 : Desingularization.NonarchimedeanAnalysis.supNorm (y - y') ≤ s) :
    Desingularization.NonarchimedeanAnalysis.supNorm (x * y - x' * y') ≤ s := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hxb (hasBoundedCoeffs_of_hasIntegralCoeffs hy)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hx') hyb)).trans
    (max_le ?_ ?_)
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le hxb (hasBoundedCoeffs_of_hasIntegralCoeffs hy)).trans (by
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs hy, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (x - x'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg y])
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hx') hyb).trans (by
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs hx', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (y - y'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg x'])

lemma hasIntegralCoeffs_monomialSubst {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I) := by
  show Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod]
  exact Subring.prod_mem _ fun m _ => Subring.pow_mem _ (hA m) _

lemma hasIntegralCoeffs_pow {x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (x ^ n) :=
  show x ^ n ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P from Subring.pow_mem _ hx _

lemma supNorm_pow_sub_pow_le {x x' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x) (hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x') {s : ℝ} (hs : 0 ≤ s)
    (h : Desingularization.NonarchimedeanAnalysis.supNorm (x - x') ≤ s) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x ^ n - x' ^ n) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (x ^ n - x' ^ n) ≤ s := by
  induction n with
  | zero => simp only [pow_zero, sub_self]; exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact hs⟩
  | succ n ih =>
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x - x') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs hx) (hasBoundedCoeffs_of_hasIntegralCoeffs hx')
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hx _)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hx' _)), ?_⟩
    rw [pow_succ, pow_succ]
    exact supNorm_mul_sub_mul_le (hasIntegralCoeffs_pow hx' n) hx hs ih.1 hb ih.2 h

lemma supNorm_monomialSubst_sub_le {A A' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A m)) (hA' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A' m))
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (A m - A' m) ≤ s) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A' I) ≤ s := by
  induction I using Finsupp.induction with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hs]
  | single_add m n I _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add]
    have e1 : ∀ B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst B (Finsupp.single m n) = B m ^ n := fun B => by
      simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
    rw [e1, e1]
    have hb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst hA I)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst hA' I))
    have hp := supNorm_pow_sub_pow_le (hA m) (hA' m) hs (h m) n
    exact supNorm_mul_sub_mul_le (hasIntegralCoeffs_pow (hA' m) n) (hasIntegralCoeffs_monomialSubst hA I) hs hp.1 hb hp.2 ih

variable [CompleteSpace P] {r : ℝ}

theorem supNorm_comp_sub_comp_le {A A' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A') (hr0 : 0 ≤ r)
    (hr1 : r < 1) {s : ℝ} (hs : 0 ≤ s) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (A m - A' m) ≤ s) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp A' f) ≤ s * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg hs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun J => ?_
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA hr0 hr1 hf J).tsum_sub
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA' hr0 hr1 hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm s]
  refine mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  have hb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst (fun m => (hA m).1) I))
    (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst (fun m => (hA' m).1) I))
  rw [← map_sub]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb J).trans
    (supNorm_monomialSubst_sub_le (fun m => (hA m).1) (fun m => (hA' m).1) hs h I)

lemma constantCoeff_comp {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (A m)) f := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA hr0 hr1 (a := 0) (fun m => by simpa using hr0) hf
  rw [evalTsum_zero] at h
  rw [h]
  congr 1; funext m; exact evalTsum_zero _

lemma comp_sub {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hr0 : 0 ≤ r) (hr1 : r < 1) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp A g := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA hr0 hr1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
