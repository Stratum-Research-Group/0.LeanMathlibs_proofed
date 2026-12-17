import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscGaussNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma prod_pow_eq_pow_degree {M : Type*} [CommMonoid M] (a : M) (d : σ →₀ ℕ) :
    (d.prod fun _ n => a ^ n) = a ^ Finsupp.degree d := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

lemma radiusPow_const (r : ℝ) (d : σ →₀ ℕ) : radiusPow (fun _ => r) d = r ^ Finsupp.degree d := prod_pow_eq_pow_degree r d

lemma isUnitIn_top_iff (x : K) : IsUnitIn (⊤ : Subalgebra k K) x ↔ x ≠ 0 := by
  simp [IsUnitIn]

lemma toFun_mul_of_support_eq_top {w : SeminormPoint k K} (ht : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [ht]; trivial) y (by rw [ht]; trivial)

lemma toFun_pow_of_support_eq_top {w : SeminormPoint k K} (ht : w.R = ⊤) (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, toFun_mul_of_support_eq_top ht, ih, pow_succ]

lemma toFun_pos_of_support_eq_top {w : SeminormPoint k K} (ht : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  rcases (w.nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso
    have := (w.supp x (by rw [ht]; trivial)).1 h.symm
    rw [ht, isUnitIn_top_iff] at this
    exact this hx

structure PushSetting (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (A : Subalgebra k K) (h : K) (m : ℝ) : Prop where
  mv : IsConstantCoeffSection q
  top : η.R = ⊤
  le1 : ∀ f ∈ A, η.v f ≤ 1
  hA : h ∈ A
  keep : Preserves (rescaleFamily (fun _ => h) q) A
  m0 : 0 < m
  mh : m < η.v h ^ 2

noncomputable def moveGaussNorm (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (m : ℝ) (f : K) : ℝ := gaussNorm η (fun _ => m) (q f)

namespace PushSetting
variable {q : PowerSeriesHom k K σ} {η : SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushSetting q η A h m)
include P

lemma toFun_h_pos : 0 < η.v h := by
  have h2 : 0 < η.v h ^ 2 := lt_trans P.m0 P.mh
  rcases (η.nonneg h).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at h2; norm_num at h2

lemma toFun_h_le_one : η.v h ≤ 1 := P.le1 h P.hA

lemma radius_div_pos : 0 < m / η.v h := div_pos P.m0 P.toFun_h_pos

lemma radius_div_lt_toFun_h : m / η.v h < η.v h := by
  rw [div_lt_iff₀ P.toFun_h_pos, ← pow_two]; exact P.mh

lemma radius_div_lt_one : m / η.v h < 1 := lt_of_lt_of_le P.radius_div_lt_toFun_h P.toFun_h_le_one

lemma toFun_coeff_mul_pow_degree_le_one (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) : η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d ≤ 1 := by
  have := P.keep f hf d
  simp only [rescaleFamily, coeff_rescale, prod_pow_eq_pow_degree] at this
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
        exact pow_nonneg P.radius_div_pos.le _
    _ = _ := one_mul _

lemma radius_nonneg : ∀ _ : σ, (0 : ℝ) ≤ m := fun _ => P.m0.le

lemma isBoundedOnPolydisc_one (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc η (fun _ => m) (q f) 1 :=
  ⟨fun d => by rw [P.top]; trivial, fun d => le_trans (P.gaussNormTerm_le_pow_degree f hf d) (pow_le_one₀ P.radius_div_pos.le P.radius_div_lt_one.le)⟩

lemma gaussNormTerm_zero (f : K) : gaussNormTerm η (fun _ => m) (q f) 0 = η.v f := by
  unfold gaussNormTerm; rw [radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, P.mv f]

end PushSetting

namespace PushSetting
variable {q : PowerSeriesHom k K σ} {η : SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushSetting q η A h m)
include P

lemma toFun_le_moveGaussNorm (f : K) (hf : f ∈ A) : η.v f ≤ moveGaussNorm q η m f := by
  rw [← P.gaussNormTerm_zero f]; exact gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm (P.isBoundedOnPolydisc_one f hf)) 0

lemma moveGaussNorm_le_one (f : K) (hf : f ∈ A) : moveGaussNorm q η m f ≤ 1 := gaussNorm_le_of_isBoundedOnPolydisc (P.isBoundedOnPolydisc_one f hf)

lemma moveGaussNorm_pos (f : K) (hf : f ∈ A) (h0 : f ≠ 0) : 0 < moveGaussNorm q η m f :=
  lt_of_lt_of_le (toFun_pos_of_support_eq_top P.top h0) (P.toFun_le_moveGaussNorm f hf)

lemma moveGaussNorm_mul (hGaussBoundRules : GaussBoundRules k) [Finite σ] (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    moveGaussNorm q η m (f * g) = moveGaussNorm q η m f * moveGaussNorm q η m g := by
  unfold moveGaussNorm; rw [map_mul]; exact gaussNorm_mul hGaussBoundRules P.radius_nonneg (P.isBoundedOnPolydisc_one f hf) (P.isBoundedOnPolydisc_one g hg)

lemma moveGaussNorm_add_le (hGaussBoundRules : GaussBoundRules k) (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    moveGaussNorm q η m (f + g) ≤ max (moveGaussNorm q η m f) (moveGaussNorm q η m g) := by
  unfold moveGaussNorm; rw [map_add]; exact gaussNorm_add_le hGaussBoundRules P.radius_nonneg (P.isBoundedOnPolydisc_one f hf) (P.isBoundedOnPolydisc_one g hg)

lemma moveGaussNorm_one : moveGaussNorm q η m 1 = 1 :=
  le_antisymm (P.moveGaussNorm_le_one 1 (Subalgebra.one_mem _)) (by rw [← η.one]; exact P.toFun_le_moveGaussNorm 1 (Subalgebra.one_mem _))

end PushSetting
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
