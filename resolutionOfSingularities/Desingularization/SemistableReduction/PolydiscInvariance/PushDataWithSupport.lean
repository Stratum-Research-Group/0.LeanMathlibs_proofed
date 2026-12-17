import Desingularization.SemistableReduction.PolydiscInvariance.PushedPointBounds
import Desingularization.SemistableReduction.PolydiscInvariance.PolydiscInvariantRing
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem toFun_pow (w : Desingularization.LogRegularModels.SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

structure PushDataWithSupport (q : SeriesAlgHom k K σ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (A : Subalgebra k K) (h : K) (m : ℝ) : Prop where
  mv : IsDeformation q
  le : A ≤ η.R
  le1 : ∀ f ∈ A, η.v f ≤ 1
  hA : h ∈ A
  hU : Desingularization.LogRegularModels.IsUnitIn η.R h
  keep : PreservesCoeffs (rescaleSeries (fun _ => h) q) A
  m0 : 0 < m
  mh : m < η.v h ^ 2
  pos : ∀ f ∈ A, f ≠ 0 → ∃ d, 0 < η.v (coeff d (q f))

namespace PushDataWithSupport
variable {q : SeriesAlgHom k K σ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushDataWithSupport q η A h m)
include P

lemma toFun_h_pos : 0 < η.v h := by
  rcases (η.nonneg h).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd ((η.supp h P.hU.1).1 h1.symm) (not_not.2 P.hU)

lemma toFun_h_le_one : η.v h ≤ 1 := P.le1 h P.hA

lemma h_ne_zero : h ≠ 0 := P.hU.2.1

lemma radius_div_pos : 0 < m / η.v h := div_pos P.m0 P.toFun_h_pos

lemma radius_div_lt_toFun_h : m / η.v h < η.v h := by
  rw [div_lt_iff₀ P.toFun_h_pos, ← pow_two]
  exact P.mh

lemma radius_div_lt_one : m / η.v h < 1 := lt_of_lt_of_le P.radius_div_lt_toFun_h P.toFun_h_le_one

lemma radius_nonneg : ∀ _ : σ, (0 : ℝ) ≤ m := fun _ => P.m0.le

lemma radius_le_one : m ≤ 1 := by
  have h0 := P.mh
  have h1 : η.v h ^ 2 ≤ 1 := pow_le_one₀ (η.nonneg h) P.toFun_h_le_one
  linarith

lemma pow_degree_mul_coeff_mem (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) : h ^ Finsupp.degree e * coeff e (q f) ∈ A := by
  have hk := P.keep f hf e
  simp only [rescaleSeries, coeff_rescale, prod_const_pow_eq_pow_degree] at hk
  exact hk

lemma coeff_mem_ring (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) : coeff e (q f) ∈ η.R := by
  have e1 : coeff e (q f) = h ^ Finsupp.degree e * coeff e (q f) * h⁻¹ ^ Finsupp.degree e := by
    rw [mul_comm (h ^ _), mul_assoc, ← mul_pow, mul_inv_cancel₀ P.h_ne_zero, one_pow, mul_one]
  rw [e1]
  exact η.R.mul_mem (P.le (P.pow_degree_mul_coeff_mem f hf e)) (η.R.pow_mem P.hU.2.2 _)

lemma toFun_coeff_mul_pow_degree_le_one (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) : η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d ≤ 1 := by
  have e := P.le1 _ (P.pow_degree_mul_coeff_mem f hf d)
  rwa [η.mul _ (η.R.pow_mem P.hU.1 _) _ (P.coeff_mem_ring f hf d), toFun_pow η P.hU.1, mul_comm] at e

lemma gaussNormTerm_le_pow_degree (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) :
    gaussNormTerm η (fun _ => m) (q f) d ≤ (m / η.v h) ^ Finsupp.degree d := by
  have c := P.toFun_coeff_mul_pow_degree_le_one f hf d
  have hm : m = m / η.v h * η.v h := by field_simp [P.toFun_h_pos.ne']
  unfold gaussNormTerm
  rw [radiusPow_const]
  conv_lhs => rw [hm, mul_pow, ← mul_assoc]
  calc η.v (coeff d (q f)) * (m / η.v h) ^ Finsupp.degree d * η.v h ^ Finsupp.degree d
      = η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d * (m / η.v h) ^ Finsupp.degree d := by ring
    _ ≤ 1 * (m / η.v h) ^ Finsupp.degree d := by
        gcongr
        exact pow_nonneg P.radius_div_pos.le _
    _ = _ := one_mul _

lemma isBoundedOnPolydisc_one (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc η (fun _ => m) (q f) 1 :=
  ⟨fun d => P.coeff_mem_ring f hf d,
    fun d => le_trans (P.gaussNormTerm_le_pow_degree f hf d) (pow_le_one₀ P.radius_div_pos.le P.radius_div_lt_one.le)⟩

lemma gaussNormTerm_zero (f : K) : gaussNormTerm η (fun _ => m) (q f) 0 = η.v f := by
  unfold gaussNormTerm
  rw [radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, P.mv f]

lemma exists_gaussNormTerm_pos (f : K) (hf : f ∈ A) (h0 : f ≠ 0) : ∃ d, 0 < gaussNormTerm η (fun _ => m) (q f) d := by
  obtain ⟨d, hd⟩ := P.pos f hf h0
  exact ⟨d, mul_pos hd (radiusPow_const_pos P.m0 d)⟩

lemma exists_forall_gaussNormTerm_le [Finite σ] (f : K) (hf : f ∈ A) :
    ∃ d₀, ∀ d, gaussNormTerm η (fun _ => m) (q f) d ≤ gaussNormTerm η (fun _ => m) (q f) d₀ := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨0, fun d => ?_⟩
    simp [gaussNormTerm, toFun_zero]
  obtain ⟨d₁, pos⟩ := P.exists_gaussNormTerm_pos f hf hf0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one pos P.radius_div_lt_one
  let S := insert d₁ (Finsupp.finite_of_degree_lt (σ := σ) N).toFinset
  obtain ⟨d₀, hd₀, hmax⟩ :=
    S.exists_max_image (gaussNormTerm η (fun _ => m) (q f)) ⟨d₁, Finset.mem_insert_self _ _⟩
  refine ⟨d₀, fun d => ?_⟩
  by_cases hd : d ∈ S
  · exact hmax d hd
  · have hdeg : N ≤ Finsupp.degree d := by
      by_contra hc
      apply hd
      exact Finset.mem_insert_of_mem (by simpa using (not_le.mp hc))
    calc gaussNormTerm η (fun _ => m) (q f) d ≤ (m / η.v h) ^ Finsupp.degree d := P.gaussNormTerm_le_pow_degree f hf d
      _ ≤ (m / η.v h) ^ N := pow_le_pow_of_le_one P.radius_div_pos.le P.radius_div_lt_one.le hdeg
      _ ≤ gaussNormTerm η (fun _ => m) (q f) d₁ := hN.le
      _ ≤ _ := hmax d₁ (Finset.mem_insert_self _ _)

lemma exists_gaussNormTerm_eq_gaussNormAtRadius [Finite σ] (f : K) (hf : f ∈ A) : ∃ d, gaussNormTerm η (fun _ => m) (q f) d = gaussNormAtRadius q η m f := by
  obtain ⟨d₀, hd⟩ := P.exists_forall_gaussNormTerm_le f hf
  exact ⟨d₀, (gaussNorm_eq_gaussNormTerm_of_forall_le hd).symm⟩

lemma isBoundedOnPolydisc_gaussNormAtRadius (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc η (fun _ => m) (q f) (gaussNormAtRadius q η m f) := isBoundedOnPolydisc_gaussNorm (P.isBoundedOnPolydisc_one f hf)

lemma gaussNormTerm_le_gaussNormAtRadius (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) : gaussNormTerm η (fun _ => m) (q f) d ≤ gaussNormAtRadius q η m f :=
  gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm (P.isBoundedOnPolydisc_one f hf)) d

lemma toFun_le_gaussNormAtRadius (f : K) (hf : f ∈ A) : η.v f ≤ gaussNormAtRadius q η m f := by
  rw [← P.gaussNormTerm_zero f]
  exact P.gaussNormTerm_le_gaussNormAtRadius f hf 0

lemma gaussNormAtRadius_le_one (f : K) (hf : f ∈ A) : gaussNormAtRadius q η m f ≤ 1 := gaussNorm_le_of_isBoundedOnPolydisc (P.isBoundedOnPolydisc_one f hf)

lemma gaussNormAtRadius_pos (f : K) (hf : f ∈ A) (h0 : f ≠ 0) : 0 < gaussNormAtRadius q η m f := by
  obtain ⟨d, hd⟩ := P.exists_gaussNormTerm_pos f hf h0
  exact lt_of_lt_of_le hd (P.gaussNormTerm_le_gaussNormAtRadius f hf d)

lemma gaussNormAtRadius_mul (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    gaussNormAtRadius q η m (f * g) = gaussNormAtRadius q η m f * gaussNormAtRadius q η m g := by
  unfold gaussNormAtRadius
  rw [map_mul]
  exact gaussNorm_mul hWeightedBoundProperties P.radius_nonneg (P.isBoundedOnPolydisc_one f hf) (P.isBoundedOnPolydisc_one g hg)

lemma gaussNormAtRadius_add_le (hWeightedBoundProperties : WeightedBoundProperties k) (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    gaussNormAtRadius q η m (f + g) ≤ max (gaussNormAtRadius q η m f) (gaussNormAtRadius q η m g) := by
  unfold gaussNormAtRadius
  rw [map_add]
  exact gaussNorm_add_le hWeightedBoundProperties P.radius_nonneg (P.isBoundedOnPolydisc_one f hf) (P.isBoundedOnPolydisc_one g hg)

lemma gaussNormAtRadius_one : gaussNormAtRadius q η m 1 = 1 :=
  le_antisymm (P.gaussNormAtRadius_le_one 1 (Subalgebra.one_mem _))
    (by rw [← η.one]; exact P.toFun_le_gaussNormAtRadius 1 (Subalgebra.one_mem _))

lemma gaussNormAtRadius_le_max (f : K) (hf : f ∈ A) : gaussNormAtRadius q η m f ≤ max (η.v f) (m / η.v h) := by
  refine ciSup_le fun d => ?_
  by_cases hd : d = 0
  · subst hd
    rw [P.gaussNormTerm_zero]
    exact le_max_left _ _
  · refine le_trans (P.gaussNormTerm_le_pow_degree f hf d) (le_trans ?_ (le_max_right _ _))
    exact pow_le_of_le_one P.radius_div_pos.le P.radius_div_lt_one.le (by rwa [Ne, Finsupp.degree_eq_zero_iff])

lemma gaussNormAtRadius_eq_of_div_mem (f : K) (hf : f ∈ A) (h0 : f ≠ 0) (hd : h / f ∈ A) : gaussNormAtRadius q η m f = η.v f := by
  refine le_antisymm (le_trans (P.gaussNormAtRadius_le_max f hf) (max_le le_rfl ?_)) (P.toFun_le_gaussNormAtRadius f hf)
  have e : η.v h = η.v f * η.v (h / f) := by
    rw [← η.mul _ (P.le hf) _ (P.le hd)]
    congr 1
    field_simp
  have hle : η.v h ≤ η.v f := by
    rw [e]
    exact mul_le_of_le_one_right (η.nonneg _) (P.le1 _ hd)
  exact le_trans P.radius_div_lt_toFun_h.le hle

end PushDataWithSupport
end Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
