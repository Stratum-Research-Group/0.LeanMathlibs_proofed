import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedPointInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PolydiscRescaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem toFun_pow (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

structure PushSupportHypotheses (q : PowerSeriesHom vk K σ) (η : SeminormPoint vk K) (A : Subalgebra vk.integer K) (h : K) (m : ℝ) : Prop where
  mv : IsDeformationMap q
  le : A ≤ η.R
  le1 : ∀ f ∈ A, η.v f ≤ 1
  hA : h ∈ A
  hU : IsUnitIn η.R h
  keep : MapsCoeffsInto (rescaleBy (fun _ => h) q) A
  m0 : 0 < m
  mh : m < η.v h ^ 2
  pos : ∀ f ∈ A, f ≠ 0 → ∃ d, 0 < η.v (coeff d (q f))

namespace PushSupportHypotheses
variable {q : PowerSeriesHom vk K σ} {η : SeminormPoint vk K} {A : Subalgebra vk.integer K} {h : K} {m : ℝ} (P : PushSupportHypotheses q η A h m)
include P

lemma apply_h_pos : 0 < η.v h := by
  rcases (η.nonneg h).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd ((η.supp h P.hU.1).1 h1.symm) (not_not.2 P.hU)

lemma apply_h_le_one : η.v h ≤ 1 := P.le1 h P.hA
lemma h_ne_zero : h ≠ 0 := P.hU.2.1
lemma radius_div_pos : 0 < m / η.v h := div_pos P.m0 P.apply_h_pos
lemma radius_div_lt : m / η.v h < η.v h := by
  rw [div_lt_iff₀ P.apply_h_pos, ← pow_two]; exact P.mh
lemma radius_div_lt_one : m / η.v h < 1 := lt_of_lt_of_le P.radius_div_lt P.apply_h_le_one
lemma radius_nonneg : ∀ _ : σ, (0 : ℝ) ≤ m := fun _ => P.m0.le
lemma radius_le_one : m ≤ 1 := by
  have := P.mh
  have h1 : η.v h ^ 2 ≤ 1 := pow_le_one₀ (η.nonneg h) P.apply_h_le_one
  linarith

lemma pow_degree_mul_coeff_mem (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) : h ^ Finsupp.degree e * coeff e (q f) ∈ A := by
  have := P.keep f hf e
  simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree] at this
  exact this

lemma coeff_mem_support (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) : coeff e (q f) ∈ η.R := by
  have e1 : coeff e (q f) = h ^ Finsupp.degree e * coeff e (q f) * h⁻¹ ^ Finsupp.degree e := by
    rw [mul_comm (h ^ _), mul_assoc, ← mul_pow, mul_inv_cancel₀ P.h_ne_zero, one_pow, mul_one]
  rw [e1]; exact η.R.mul_mem (P.le (P.pow_degree_mul_coeff_mem f hf e)) (η.R.pow_mem P.hU.2.2 _)

lemma toFun_coeff_mul_pow_degree_le_one (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) : η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d ≤ 1 := by
  have e := P.le1 _ (P.pow_degree_mul_coeff_mem f hf d)
  rwa [η.mul _ (η.R.pow_mem P.hU.1 _) _ (P.coeff_mem_support f hf d), toFun_pow η P.hU.1, mul_comm] at e

lemma gaussNormTerm_le_pow_degree (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) :
    gaussNormTerm η (fun _ => m) (q f) d ≤ (m / η.v h) ^ Finsupp.degree d := by
  have c := P.toFun_coeff_mul_pow_degree_le_one f hf d
  have hm : m = m / η.v h * η.v h := by field_simp [P.apply_h_pos.ne']
  unfold gaussNormTerm; rw [radiusPow_const]
  conv_lhs => rw [hm, mul_pow, ← mul_assoc]
  calc η.v (coeff d (q f)) * (m / η.v h) ^ Finsupp.degree d * η.v h ^ Finsupp.degree d
      = η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d * (m / η.v h) ^ Finsupp.degree d := by ring
    _ ≤ 1 * (m / η.v h) ^ Finsupp.degree d := by
        gcongr
        exact pow_nonneg P.radius_div_pos.le _
    _ = _ := one_mul _

lemma bd_one (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc η (fun _ => m) (q f) 1 :=
  ⟨fun d => P.coeff_mem_support f hf d, fun d => le_trans (P.gaussNormTerm_le_pow_degree f hf d) (pow_le_one₀ P.radius_div_pos.le P.radius_div_lt_one.le)⟩

lemma gaussNormTerm_zero (f : K) : gaussNormTerm η (fun _ => m) (q f) 0 = η.v f := by
  unfold gaussNormTerm; rw [radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, P.mv f]

lemma exists_gaussNormTerm_pos (f : K) (hf : f ∈ A) (h0 : f ≠ 0) : ∃ d, 0 < gaussNormTerm η (fun _ => m) (q f) d := by
  obtain ⟨d, hd⟩ := P.pos f hf h0
  exact ⟨d, mul_pos hd (radiusPow_pos P.m0 d)⟩

lemma exists_forall_gaussNormTerm_le [Finite σ] (f : K) (hf : f ∈ A) : ∃ d₀, ∀ d, gaussNormTerm η (fun _ => m) (q f) d ≤ gaussNormTerm η (fun _ => m) (q f) d₀ := by
  classical
  by_cases hf0 : f = 0
  · subst hf0; refine ⟨0, fun d => ?_⟩; simp [gaussNormTerm, toFun_zero]
  obtain ⟨d₁, pos⟩ := P.exists_gaussNormTerm_pos f hf hf0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one pos P.radius_div_lt_one
  let S := insert d₁ (Finsupp.finite_of_degree_lt (σ := σ) N).toFinset
  obtain ⟨d₀, hd₀, hmax⟩ := S.exists_max_image (gaussNormTerm η (fun _ => m) (q f)) ⟨d₁, Finset.mem_insert_self _ _⟩
  refine ⟨d₀, fun d => ?_⟩
  by_cases hd : d ∈ S
  · exact hmax d hd
  · have hdeg : N ≤ Finsupp.degree d := by
      by_contra hc; apply hd
      exact Finset.mem_insert_of_mem (by simpa using (not_le.mp hc))
    calc gaussNormTerm η (fun _ => m) (q f) d ≤ (m / η.v h) ^ Finsupp.degree d := P.gaussNormTerm_le_pow_degree f hf d
      _ ≤ (m / η.v h) ^ N := pow_le_pow_of_le_one P.radius_div_pos.le P.radius_div_lt_one.le hdeg
      _ ≤ gaussNormTerm η (fun _ => m) (q f) d₁ := hN.le
      _ ≤ _ := hmax d₁ (Finset.mem_insert_self _ _)

lemma exists_gaussNormTerm_eq_radiusGaussNorm [Finite σ] (f : K) (hf : f ∈ A) : ∃ d, gaussNormTerm η (fun _ => m) (q f) d = radiusGaussNorm q η m f := by
  obtain ⟨d₀, hd⟩ := P.exists_forall_gaussNormTerm_le f hf
  exact ⟨d₀, (gaussNorm_eq_gaussNormTerm_of_forall_le hd).symm⟩

lemma isBoundedOnPolydisc_radiusGaussNorm (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc η (fun _ => m) (q f) (radiusGaussNorm q η m f) := isBoundedOnPolydisc_gaussNorm (P.bd_one f hf)

lemma tm_le_nu (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) : gaussNormTerm η (fun _ => m) (q f) d ≤ radiusGaussNorm q η m f :=
  gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm (P.bd_one f hf)) d

lemma apply_le_radiusGaussNorm (f : K) (hf : f ∈ A) : η.v f ≤ radiusGaussNorm q η m f := by
  rw [← P.gaussNormTerm_zero f]; exact P.tm_le_nu f hf 0

lemma radiusGaussNorm_le_one (f : K) (hf : f ∈ A) : radiusGaussNorm q η m f ≤ 1 := gaussNorm_le (P.bd_one f hf)

lemma radiusGaussNorm_pos (f : K) (hf : f ∈ A) (h0 : f ≠ 0) : 0 < radiusGaussNorm q η m f := by
  obtain ⟨d, hd⟩ := P.exists_gaussNormTerm_pos f hf h0
  exact lt_of_lt_of_le hd (P.tm_le_nu f hf d)

lemma radiusGaussNorm_mul (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    radiusGaussNorm q η m (f * g) = radiusGaussNorm q η m f * radiusGaussNorm q η m g := by
  unfold radiusGaussNorm; rw [map_mul]; exact gaussNorm_mul hWeightedBoundProperties P.radius_nonneg (P.bd_one f hf) (P.bd_one g hg)

lemma radiusGaussNorm_add_le_max (hWeightedBoundProperties : WeightedBoundProperties vk) (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    radiusGaussNorm q η m (f + g) ≤ max (radiusGaussNorm q η m f) (radiusGaussNorm q η m g) := by
  unfold radiusGaussNorm; rw [map_add]; exact gaussNorm_add_le hWeightedBoundProperties P.radius_nonneg (P.bd_one f hf) (P.bd_one g hg)

lemma radiusGaussNorm_one : radiusGaussNorm q η m 1 = 1 :=
  le_antisymm (P.radiusGaussNorm_le_one 1 (Subalgebra.one_mem _)) (by rw [← η.one]; exact P.apply_le_radiusGaussNorm 1 (Subalgebra.one_mem _))

lemma radiusGaussNorm_le_max (f : K) (hf : f ∈ A) : radiusGaussNorm q η m f ≤ max (η.v f) (m / η.v h) := by
  refine ciSup_le fun d => ?_
  by_cases hd : d = 0
  · subst hd; rw [P.gaussNormTerm_zero]; exact le_max_left _ _
  · refine le_trans (P.gaussNormTerm_le_pow_degree f hf d) (le_trans ?_ (le_max_right _ _))
    exact pow_le_of_le_one P.radius_div_pos.le P.radius_div_lt_one.le (by rwa [Ne, Finsupp.degree_eq_zero_iff])

lemma radiusGaussNorm_eq_apply_of_div_mem (f : K) (hf : f ∈ A) (h0 : f ≠ 0) (hd : h / f ∈ A) : radiusGaussNorm q η m f = η.v f := by
  refine le_antisymm (le_trans (P.radiusGaussNorm_le_max f hf) (max_le le_rfl ?_)) (P.apply_le_radiusGaussNorm f hf)
  have e : η.v h = η.v f * η.v (h / f) := by
    rw [← η.mul _ (P.le hf) _ (P.le hd)]; congr 1; field_simp
  have : η.v h ≤ η.v f := by
    rw [e]; exact mul_le_of_le_one_right (η.nonneg _) (P.le1 _ hd)
  exact le_trans P.radius_div_lt.le this

end PushSupportHypotheses
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
