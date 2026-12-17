import Desingularization.LogResolution.AdditivePolynomials.PBasisCombination
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma hasIntegralCoeffs_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I).trans h

lemma hasIntegralCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma hasIntegralCoeffs_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma hasIntegralCoeffs_mul_of_hasIntegralCoeffs {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) :=
  hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg))
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)).trans
      (mul_le_one₀ (supNorm_le_one_of_hasIntegralCoeffs hf) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (supNorm_le_one_of_hasIntegralCoeffs hg)))

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c) (by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]; exact hc)

def integralSubring (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | HasIntegralCoeffs f}
  one_mem' := hasIntegralCoeffs_C (by simp)
  zero_mem' := fun I => by simp
  add_mem' := hasIntegralCoeffs_add
  neg_mem' := hasIntegralCoeffs_neg
  mul_mem' := hasIntegralCoeffs_mul_of_hasIntegralCoeffs

def normLtOneAddSubgroup (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : AddSubgroup (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | HasBoundedCoeffs f ∧ Desingularization.NonarchimedeanAnalysis.supNorm f < 1}
  zero_mem' := ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_lt_one⟩
  add_mem' := fun ha hb => ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add ha.1 hb.1, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le ha.1 hb.1).trans_lt (max_lt ha.2 hb.2)⟩
  neg_mem' := fun ha => ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg ha.1, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_neg]; exact ha.2⟩

lemma hasIntegralCoeffs_inv {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (h1 : ‖constantCoeff f‖ = 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f⁻¹ := by
  classical
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · rw [norm_inv, h1, inv_one]
    · rw [norm_mul, norm_neg, norm_inv, h1, inv_one, one_mul]
      refine norm_sum_le_one _ _ fun x hx => ?_
      split_ifs with hlt
      · rw [norm_mul]
        exact mul_le_one₀ (hf _) (norm_nonneg _) (ih _ hlt)
      · simp

lemma norm_natCast_eq_one {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} (h0 : 0 < n) (hlt : n < p) :
    ‖(n : P)‖ = 1 := by
  have hz : ((n : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    intro hd
    exact absurd (Nat.le_of_dvd h0 hd) (not_le.2 hlt)
  set m := ((n : ZMod p)⁻¹).val
  have hzm : ((n * m : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hz]
  have e : ((n * m : ℕ) : P) = 1 := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) P), hzm, map_one]
  have h2 : ‖(n : P)‖ * ‖(m : P)‖ = 1 := by rw [← norm_mul, ← Nat.cast_mul, e, norm_one]
  have hn1 := IsUltrametricDist.norm_natCast_le_one P n
  have hm1 := IsUltrametricDist.norm_natCast_le_one P m
  nlinarith [norm_nonneg (n : P), norm_nonneg (m : P)]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
