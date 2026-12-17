import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ScalingMap
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma isIntegral_of_bddAbove {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, hf⟩

lemma supNorm_le_of_isIntegral {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : supNorm f ≤ 1 := supNorm_le zero_le_one hf

lemma isIntegral_of_supNorm {f : series j P} (hb : IsBounded f) (h : supNorm f ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f :=
  fun I => (norm_coeff_le_supNorm hb I).trans h

lemma isIntegral_add {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_neg {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma isIntegral_mul {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f * g) :=
  isIntegral_of_supNorm (hasBoundedCoeffs_mul (isIntegral_of_bddAbove hf) (isIntegral_of_bddAbove hg))
    ((supNorm_mul_le (isIntegral_of_bddAbove hf) (isIntegral_of_bddAbove hg)).trans
      (mul_le_one₀ (supNorm_le_of_isIntegral hf) (supNorm_nonneg _) (supNorm_le_of_isIntegral hg)))

lemma isIntegral_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C c : series j P) :=
  isIntegral_of_supNorm (hasBoundedCoeffs_C c) (by rw [supNorm_C]; exact hc)

def integralSubring (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring (series j P) where
  carrier := {f | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f}
  one_mem' := isIntegral_C (by simp)
  zero_mem' := fun I => by simp
  add_mem' := isIntegral_add
  neg_mem' := isIntegral_neg
  mul_mem' := isIntegral_mul

def smallElements (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : AddSubgroup (series j P) where
  carrier := {f | IsBounded f ∧ supNorm f < 1}
  zero_mem' := ⟨hasBoundedCoeffs_zero, by rw [supNorm_zero]; exact zero_lt_one⟩
  add_mem' := fun ha hb => ⟨hasBoundedCoeffs_add ha.1 hb.1, (supNorm_add_le ha.1 hb.1).trans_lt (max_lt ha.2 hb.2)⟩
  neg_mem' := fun ha => ⟨hasBoundedCoeffs_neg ha.1, by rw [supNorm_neg]; exact ha.2⟩

lemma isIntegral_inv {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (h1 : ‖constantCoeff f‖ = 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f⁻¹ := by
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
  have h2 : ‖(n : P)‖ * ‖(m : P)‖ = 1 := by
    rw [← norm_mul, ← Nat.cast_mul, e, norm_one]
  have hn1 := IsUltrametricDist.norm_natCast_le_one P n
  have hm1 := IsUltrametricDist.norm_natCast_le_one P m
  nlinarith [norm_nonneg (n : P), norm_nonneg (m : P)]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
