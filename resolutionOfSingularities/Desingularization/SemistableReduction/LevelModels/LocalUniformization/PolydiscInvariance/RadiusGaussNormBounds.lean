import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma prod_pow_eq_pow_degree {M : Type*} [CommMonoid M] (a : M) (d : σ →₀ ℕ) :
    (d.prod fun _ n => a ^ n) = a ^ Finsupp.degree d := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

lemma radiusPow_const (r : ℝ) (d : σ →₀ ℕ) : radiusPow (fun _ => r) d = r ^ Finsupp.degree d := prod_pow_eq_pow_degree r d

lemma isUnitIn_top_iff (x : K) : IsUnitIn (⊤ : Subalgebra vk.integer K) x ↔ x ≠ 0 := by
  simp [IsUnitIn]

lemma toFun_mul_of_support_eq_top {w : SeminormPoint vk K} (ht : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [ht]; trivial) y (by rw [ht]; trivial)

lemma toFun_pow_of_support_eq_top {w : SeminormPoint vk K} (ht : w.R = ⊤) (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, toFun_mul_of_support_eq_top ht, ih, pow_succ]

lemma toFun_pos_of_support_eq_top {w : SeminormPoint vk K} (ht : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  rcases (w.nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso
    have := (w.supp x (by rw [ht]; trivial)).1 h.symm
    rw [ht, isUnitIn_top_iff] at this; exact this hx

structure PushHypotheses (q : PowerSeriesHom vk K σ) (η : SeminormPoint vk K) (A : Subalgebra vk.integer K) (h : K) (m : ℝ) : Prop where
  mv : IsDeformationMap q
  top : η.R = ⊤
  le1 : ∀ f ∈ A, η.v f ≤ 1
  hA : h ∈ A
  keep : MapsCoeffsInto (rescaleBy (fun _ => h) q) A
  m0 : 0 < m
  mh : m < η.v h ^ 2

noncomputable def radiusGaussNorm (q : PowerSeriesHom vk K σ) (η : SeminormPoint vk K) (m : ℝ) (f : K) : ℝ := gaussNorm η (fun _ => m) (q f)

namespace PushHypotheses
variable {q : PowerSeriesHom vk K σ} {η : SeminormPoint vk K} {A : Subalgebra vk.integer K} {h : K} {m : ℝ} (P : PushHypotheses q η A h m)
include P

lemma toFun_h_pos : 0 < η.v h := by
  have h2 : 0 < η.v h ^ 2 := lt_trans P.m0 P.mh
  rcases (η.nonneg h).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at h2; norm_num at h2

lemma toFun_h_le_one : η.v h ≤ 1 := P.le1 h P.hA

lemma h_ne_zero : h ≠ 0 := by
  intro e; have := P.toFun_h_pos; rw [e, toFun_zero] at this; exact lt_irrefl _ this

lemma radius_div_toFun_h_pos : 0 < m / η.v h := div_pos P.m0 P.toFun_h_pos

lemma radius_div_toFun_h_lt : m / η.v h < η.v h := by
  rw [div_lt_iff₀ P.toFun_h_pos, ← pow_two]; exact P.mh

lemma radius_div_toFun_h_lt_one : m / η.v h < 1 := lt_of_lt_of_le P.radius_div_toFun_h_lt P.toFun_h_le_one

lemma toFun_coeff_mul_pow_degree_le_one (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) : η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d ≤ 1 := by
  have := P.keep f hf d
  simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree] at this
  have e := P.le1 _ this
  rwa [toFun_mul_of_support_eq_top P.top, toFun_pow_of_support_eq_top P.top, mul_comm] at e

lemma gaussNormTerm_le_pow_degree (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) :
    gaussNormTerm η (fun _ => m) (q f) d ≤ (m / η.v h) ^ Finsupp.degree d := by
  have c := P.toFun_coeff_mul_pow_degree_le_one f hf d
  have hm : m = m / η.v h * η.v h := by field_simp [P.toFun_h_pos.ne']
  unfold gaussNormTerm; rw [radiusPow_const]
  conv_lhs => rw [hm, mul_pow, ← mul_assoc]
  calc η.v (coeff d (q f)) * (m / η.v h) ^ Finsupp.degree d * η.v h ^ Finsupp.degree d
      = η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d * (m / η.v h) ^ Finsupp.degree d := by ring
    _ ≤ 1 * (m / η.v h) ^ Finsupp.degree d := by
        gcongr
        exact pow_nonneg P.radius_div_toFun_h_pos.le _
    _ = _ := one_mul _

lemma radius_nonneg : ∀ _ : σ, (0 : ℝ) ≤ m := fun _ => P.m0.le

lemma isBoundedOnPolydisc_one (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc η (fun _ => m) (q f) 1 :=
  ⟨fun d => by rw [P.top]; trivial, fun d => le_trans (P.gaussNormTerm_le_pow_degree f hf d) (pow_le_one₀ P.radius_div_toFun_h_pos.le P.radius_div_toFun_h_lt_one.le)⟩

lemma gaussNormTerm_zero (f : K) : gaussNormTerm η (fun _ => m) (q f) 0 = η.v f := by
  unfold gaussNormTerm; rw [radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, P.mv f]

end PushHypotheses

namespace PushHypotheses
variable {q : PowerSeriesHom vk K σ} {η : SeminormPoint vk K} {A : Subalgebra vk.integer K} {h : K} {m : ℝ} (P : PushHypotheses q η A h m)
include P

lemma exists_gaussNormTerm_max [Finite σ] (f : K) (hf : f ∈ A) : ∃ d₀, ∀ d, gaussNormTerm η (fun _ => m) (q f) d ≤ gaussNormTerm η (fun _ => m) (q f) d₀ := by
  classical
  by_cases hf0 : f = 0
  · subst hf0; refine ⟨0, fun d => ?_⟩; simp [gaussNormTerm, toFun_zero]
  have pos : 0 < η.v f := toFun_pos_of_support_eq_top P.top hf0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one pos P.radius_div_toFun_h_lt_one
  let S := insert 0 (Finsupp.finite_of_degree_lt (σ := σ) N).toFinset
  obtain ⟨d₀, hd₀, hmax⟩ := S.exists_max_image (gaussNormTerm η (fun _ => m) (q f)) ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨d₀, fun d => ?_⟩
  by_cases hd : d ∈ S
  · exact hmax d hd
  · have hdeg : N ≤ Finsupp.degree d := by
      by_contra hc; apply hd
      exact Finset.mem_insert_of_mem (by simpa using (not_le.mp hc))
    calc gaussNormTerm η (fun _ => m) (q f) d ≤ (m / η.v h) ^ Finsupp.degree d := P.gaussNormTerm_le_pow_degree f hf d
      _ ≤ (m / η.v h) ^ N := pow_le_pow_of_le_one P.radius_div_toFun_h_pos.le P.radius_div_toFun_h_lt_one.le hdeg
      _ ≤ η.v f := hN.le
      _ = gaussNormTerm η (fun _ => m) (q f) 0 := (P.gaussNormTerm_zero f).symm
      _ ≤ _ := hmax 0 (Finset.mem_insert_self _ _)

lemma exists_gaussNormTerm_eq_radiusGaussNorm [Finite σ] (f : K) (hf : f ∈ A) : ∃ d, gaussNormTerm η (fun _ => m) (q f) d = radiusGaussNorm q η m f := by
  obtain ⟨d₀, hd⟩ := P.exists_gaussNormTerm_max f hf
  exact ⟨d₀, (gaussNorm_eq_gaussNormTerm_of_forall_le hd).symm⟩

lemma isBoundedOnPolydisc_radiusGaussNorm (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc η (fun _ => m) (q f) (radiusGaussNorm q η m f) := isBoundedOnPolydisc_gaussNorm (P.isBoundedOnPolydisc_one f hf)

lemma toFun_le_radiusGaussNorm (f : K) (hf : f ∈ A) : η.v f ≤ radiusGaussNorm q η m f := by
  rw [← P.gaussNormTerm_zero f]; exact gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm (P.isBoundedOnPolydisc_one f hf)) 0

lemma radiusGaussNorm_le_one (f : K) (hf : f ∈ A) : radiusGaussNorm q η m f ≤ 1 := gaussNorm_le (P.isBoundedOnPolydisc_one f hf)

lemma radiusGaussNorm_pos (f : K) (hf : f ∈ A) (h0 : f ≠ 0) : 0 < radiusGaussNorm q η m f :=
  lt_of_lt_of_le (toFun_pos_of_support_eq_top P.top h0) (P.toFun_le_radiusGaussNorm f hf)

lemma radiusGaussNorm_mul (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    radiusGaussNorm q η m (f * g) = radiusGaussNorm q η m f * radiusGaussNorm q η m g := by
  unfold radiusGaussNorm; rw [map_mul]; exact gaussNorm_mul hWeightedBoundProperties P.radius_nonneg (P.isBoundedOnPolydisc_one f hf) (P.isBoundedOnPolydisc_one g hg)

lemma radiusGaussNorm_add_le (hWeightedBoundProperties : WeightedBoundProperties vk) (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    radiusGaussNorm q η m (f + g) ≤ max (radiusGaussNorm q η m f) (radiusGaussNorm q η m g) := by
  unfold radiusGaussNorm; rw [map_add]; exact gaussNorm_add_le hWeightedBoundProperties P.radius_nonneg (P.isBoundedOnPolydisc_one f hf) (P.isBoundedOnPolydisc_one g hg)

lemma radiusGaussNorm_one : radiusGaussNorm q η m 1 = 1 :=
  le_antisymm (P.radiusGaussNorm_le_one 1 (Subalgebra.one_mem _)) (by rw [← η.one]; exact P.toFun_le_radiusGaussNorm 1 (Subalgebra.one_mem _))

lemma radiusGaussNorm_le_max (f : K) (hf : f ∈ A) : radiusGaussNorm q η m f ≤ max (η.v f) (m / η.v h) := by
  refine ciSup_le fun d => ?_
  by_cases hd : d = 0
  · subst hd; rw [P.gaussNormTerm_zero]; exact le_max_left _ _
  · refine le_trans (P.gaussNormTerm_le_pow_degree f hf d) (le_trans ?_ (le_max_right _ _))
    exact pow_le_of_le_one P.radius_div_toFun_h_pos.le P.radius_div_toFun_h_lt_one.le (by rwa [Ne, Finsupp.degree_eq_zero_iff])

lemma radiusGaussNorm_eq_toFun_of_div_mem (f : K) (hf : f ∈ A) (h0 : f ≠ 0) (hd : h / f ∈ A) : radiusGaussNorm q η m f = η.v f := by
  refine le_antisymm (le_trans (P.radiusGaussNorm_le_max f hf) (max_le le_rfl ?_)) (P.toFun_le_radiusGaussNorm f hf)
  have e : η.v h = η.v f * η.v (h / f) := by rw [← toFun_mul_of_support_eq_top P.top]; field_simp
  have : η.v h ≤ η.v f := by
    rw [e]; exact mul_le_of_le_one_right (η.nonneg _) (P.le1 _ hd)
  exact le_trans P.radius_div_toFun_h_lt.le this

lemma radiusGaussNorm_eq_toFun_of_isInvariantUnderPolydisc (hfix : IsInvariantUnderPolydisc η (fun _ => m) q) (f : K) (hf : f ∈ A) : radiusGaussNorm q η m f = η.v f :=
  le_antisymm (gaussNorm_le (hfix f (by rw [P.top]; trivial))) (P.toFun_le_radiusGaussNorm f hf)

end PushHypotheses
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
