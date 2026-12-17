import Desingularization.SemistableReduction.PolydiscInvariance.FormalGroupLawSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma isBoundedOnPolydisc_zero {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {t : ℝ} (ht : 0 ≤ t) : IsBoundedOnPolydisc w ρ (0 : MvPowerSeries σ K) t :=
  ⟨fun d => by simp, fun d => by simp [toFun_zero, ht]⟩

lemma isBoundedOnPolydisc_groupLaw (hWeightedBoundProperties : WeightedBoundProperties k) {w : Desingularization.LogRegularModels.SeminormPoint k K} {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (ε : σ → Bool) (i : σ) :
    IsBoundedOnPolydisc w (Sum.elim (fun _ : σ => m) (fun _ : σ => m)) (groupLaw ε i) m := by
  have hρ : ∀ j : σ ⊕ σ, 0 ≤ Sum.elim (fun _ : σ => m) (fun _ : σ => m) j :=
    fun j => by cases j <;> exact hm
  have xl := (hWeightedBoundProperties.const (w := w) hρ).2 (Sum.inl i)
  have xr := (hWeightedBoundProperties.const (w := w) hρ).2 (Sum.inr i)
  simp only [Sum.elim_inl, Sum.elim_inr] at xl xr
  unfold groupLaw
  refine (hWeightedBoundProperties.add hρ (hWeightedBoundProperties.add hρ xl xr).1 ?_).1
  split_ifs
  · exact hWeightedBoundProperties.mono (hWeightedBoundProperties.mul hρ xl xr) (fun j => ⟨hρ j, le_rfl⟩) (mul_le_of_le_one_left hm hm1)
  · exact isBoundedOnPolydisc_zero hm

namespace PushData
variable {q : SeriesAlgHom k K σ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushData q η A h m)
include P

lemma radius_le_one : m ≤ 1 := by
  have := P.mh
  have h1 : η.v h ^ 2 ≤ 1 := pow_le_one₀ (η.nonneg h) P.toFun_h_le_one
  linarith

lemma pow_degree_mul_coeff_mem (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) : h ^ Finsupp.degree e * coeff e (q f) ∈ A := by
  have := P.keep f hf e
  simp only [rescaleSeries, coeff_rescale, prod_const_pow_eq_pow_degree] at this
  exact this

lemma isBoundedOnPolydisc_coeff (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) [Fintype σ] {x : σ → K} {ε : σ → Bool}
    (hb : IsCoordinateBall k q x ε) (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) :
    IsBoundedOnPolydisc η (fun _ => m) (q (coeff e (q f))) (gaussNormAtRadius q η m f / m ^ Finsupp.degree e) := by
  have hρ : ∀ j : σ ⊕ σ, 0 ≤ Sum.elim (fun _ : σ => m) (fun _ : σ => m) j :=
    fun j => by cases j <;> exact P.m0.le
  have s := hWeightedBoundProperties.subst (c := groupLaw ε) P.radius_nonneg hρ (P.isBoundedOnPolydisc_gaussNormAtRadius f hf)
    (fun i => ⟨constantCoeff_groupLaw ε i, isBoundedOnPolydisc_groupLaw hWeightedBoundProperties P.m0.le P.radius_le_one ε i⟩)
  rw [← compExpand_eq_subst_groupLaw hA hB q x ε hb f] at s
  have := (hWeightedBoundProperties.dbl_iff (w := η) (ρ := fun _ : σ => m) (ρ' := fun _ : σ => m) q q).1 s
  refine ⟨fun d => by rw [P.top]; trivial, fun d => ?_⟩
  have hpos : 0 < m ^ Finsupp.degree e := pow_pos P.m0 _
  rw [le_div_iff₀ hpos, ← radiusPow_const]
  exact (this d e).2

lemma valueOfFraction_eq_gaussNorm_of_isBoundedOnPolydisc (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] (hfr : SpansFractionField A) (g : K) (n : ℕ) (hn : h ^ n * g ∈ A) {t : ℝ}
    (hb : IsBoundedOnPolydisc η (fun _ => m) (q g) t) : valueOfFraction q η m hfr g = gaussNorm η (fun _ => m) (q g) := by
  have hn0 : h ^ n ≠ 0 := pow_ne_zero _ P.h_ne_zero
  have hhA : h ^ n ∈ A := A.pow_mem P.hA n
  rw [P.valueOfFraction_eq_div hWeightedBoundProperties hfr hn hhA hn0 (by field_simp)]
  have e : gaussNormAtRadius q η m (h ^ n * g) = gaussNormAtRadius q η m (h ^ n) * gaussNorm η (fun _ => m) (q g) := by
    unfold gaussNormAtRadius; rw [map_mul]; exact gaussNorm_mul hWeightedBoundProperties P.radius_nonneg (P.isBoundedOnPolydisc_one _ hhA) hb
  rw [e]; field_simp [(P.gaussNormAtRadius_pos _ hhA hn0).ne']

lemma isBoundedOnPolydisc_pushedPoint_of_mem (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) [Fintype σ] {x : σ → K} {ε : σ → Bool}
    (hb : IsCoordinateBall k q x ε) (hfr : SpansFractionField A) (f : K) (hf : f ∈ A) :
    IsBoundedOnPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m) (q f) ((P.pushedPoint hWeightedBoundProperties hfr).v f) := by
  refine ⟨fun d => trivial, fun e => ?_⟩
  rw [pushedPoint_toFun, pushedPoint_toFun, P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr hf]
  have bc := P.isBoundedOnPolydisc_coeff hWeightedBoundProperties hA hB hb f hf e
  rw [P.valueOfFraction_eq_gaussNorm_of_isBoundedOnPolydisc hWeightedBoundProperties hfr _ _ (P.pow_degree_mul_coeff_mem f hf e) bc, radiusPow_const]
  have hpos : 0 < m ^ Finsupp.degree e := pow_pos P.m0 _
  have := gaussNorm_le_of_isBoundedOnPolydisc bc
  rw [le_div_iff₀ hpos] at this; exact this

lemma isInvariantUnderPolydisc_pushedPoint (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) [Fintype σ] {x : σ → K} {ε : σ → Bool}
    (hb : IsCoordinateBall k q x ε) (hfr : SpansFractionField A) : IsInvariantUnderPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m) q := by
  refine hWeightedBoundProperties.frac q P.radius_nonneg hb.1 ⟨fun _ _ => trivial, fun x' _ => ?_⟩ (P.isBoundedOnPolydisc_pushedPoint_of_mem hWeightedBoundProperties hA hB hb hfr)
  obtain ⟨a, ha, b, hb', hb0, hx⟩ := hfr x'
  exact ⟨a, ha, b, hb', (isUnitIn_top_iff (k := k) b).2 hb0, hx⟩

end PushData

lemma toFun_div_of_ring_eq_top {w : Desingularization.LogRegularModels.SeminormPoint k K} (ht : w.R = ⊤) (a b : K) (hb : b ≠ 0) :
    w.v (a / b) = w.v a / w.v b := by
  have e : w.v a = w.v (a / b) * w.v b := by rw [← toFun_mul_of_ring_eq_top ht]; field_simp
  rw [e]; field_simp [(toFun_pos_of_ring_eq_top ht hb).ne']

end Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
