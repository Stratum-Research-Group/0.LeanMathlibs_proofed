import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallGroupLaw
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma isBoundedOnPolydisc_zero {w : SeminormPoint vk K} {ρ : σ → ℝ} {t : ℝ} (ht : 0 ≤ t) : IsBoundedOnPolydisc w ρ (0 : MvPowerSeries σ K) t :=
  ⟨fun d => by simp, fun d => by simp [toFun_zero, ht]⟩

lemma isBoundedOnPolydisc_ballGroupLaw (hWeightedBoundProperties : WeightedBoundProperties vk) {w : SeminormPoint vk K} {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (ε : σ → Bool) (i : σ) :
    IsBoundedOnPolydisc w (Sum.elim (fun _ : σ => m) (fun _ : σ => m)) (ballGroupLaw ε i) m := by
  have hρ : ∀ j : σ ⊕ σ, 0 ≤ Sum.elim (fun _ : σ => m) (fun _ : σ => m) j := fun j => by
    cases j <;> exact hm
  have xl := (hWeightedBoundProperties.const (w := w) hρ).2 (Sum.inl i)
  have xr := (hWeightedBoundProperties.const (w := w) hρ).2 (Sum.inr i)
  simp only [Sum.elim_inl, Sum.elim_inr] at xl xr
  unfold ballGroupLaw
  refine (hWeightedBoundProperties.add hρ (hWeightedBoundProperties.add hρ xl xr).1 ?_).1
  split_ifs
  · exact hWeightedBoundProperties.mono (hWeightedBoundProperties.mul hρ xl xr) (fun j => ⟨hρ j, le_rfl⟩) (mul_le_of_le_one_left hm hm1)
  · exact isBoundedOnPolydisc_zero hm

namespace PushHypotheses
variable {q : PowerSeriesHom vk K σ} {η : SeminormPoint vk K} {A : Subalgebra vk.integer K} {h : K} {m : ℝ} (P : PushHypotheses q η A h m)
include P

lemma radius_le_one : m ≤ 1 := by
  have := P.mh
  have h1 : η.v h ^ 2 ≤ 1 := pow_le_one₀ (η.nonneg h) P.toFun_h_le_one
  linarith

lemma pow_degree_mul_coeff_mem (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) : h ^ Finsupp.degree e * coeff e (q f) ∈ A := by
  have := P.keep f hf e
  simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree] at this
  exact this

lemma isBoundedOnPolydisc_coeff (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsTranslationBall vk q x ε)
    (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) :
    IsBoundedOnPolydisc η (fun _ => m) (q (coeff e (q f))) (radiusGaussNorm q η m f / m ^ Finsupp.degree e) := by
  have hρ : ∀ j : σ ⊕ σ, 0 ≤ Sum.elim (fun _ : σ => m) (fun _ : σ => m) j := fun j => by
    cases j <;> exact P.m0.le
  have s := hWeightedBoundProperties.subst (c := ballGroupLaw ε) P.radius_nonneg hρ (P.isBoundedOnPolydisc_radiusGaussNorm f hf)
    (fun i => ⟨constantCoeff_ballGroupLaw ε i, isBoundedOnPolydisc_ballGroupLaw hWeightedBoundProperties P.m0.le P.radius_le_one ε i⟩)
  rw [← composeExpansions_self_eq_subst_ballGroupLaw hA hB q x ε hb f] at s
  have := (hWeightedBoundProperties.dbl_iff (w := η) (ρ := fun _ : σ => m) (ρ' := fun _ : σ => m) q q).1 s
  refine ⟨fun d => by rw [P.top]; trivial, fun d => ?_⟩
  have hpos : 0 < m ^ Finsupp.degree e := pow_pos P.m0 _
  rw [le_div_iff₀ hpos, ← radiusPow_const]
  exact (this d e).2

lemma quotientValue_eq_gaussNorm (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) (g : K) (n : ℕ) (hn : h ^ n * g ∈ A) {t : ℝ}
    (hb : IsBoundedOnPolydisc η (fun _ => m) (q g) t) : quotientValue q η m hfr g = gaussNorm η (fun _ => m) (q g) := by
  have hn0 : h ^ n ≠ 0 := pow_ne_zero _ P.h_ne_zero
  have hhA : h ^ n ∈ A := A.pow_mem P.hA n
  rw [P.quotientValue_eq_div hWeightedBoundProperties hfr hn hhA hn0 (by field_simp)]
  have e : radiusGaussNorm q η m (h ^ n * g) = radiusGaussNorm q η m (h ^ n) * gaussNorm η (fun _ => m) (q g) := by
    unfold radiusGaussNorm
    rw [map_mul]
    exact gaussNorm_mul hWeightedBoundProperties P.radius_nonneg (P.isBoundedOnPolydisc_one _ hhA) hb
  rw [e]
  field_simp [(P.radiusGaussNorm_pos _ hhA hn0).ne']

lemma isBoundedOnPolydisc_pushedPoint_of_mem (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsTranslationBall vk q x ε)
    (hfr : IsFractionSubalgebra A) (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m) (q f) ((P.pushedPoint hWeightedBoundProperties hfr).v f) := by
  refine ⟨fun d => trivial, fun e => ?_⟩
  rw [pushedPoint_toFun, pushedPoint_toFun, P.quotientValue_of_mem hWeightedBoundProperties hfr hf]
  have bc := P.isBoundedOnPolydisc_coeff hWeightedBoundProperties hA hB hb f hf e
  rw [P.quotientValue_eq_gaussNorm hWeightedBoundProperties hfr _ _ (P.pow_degree_mul_coeff_mem f hf e) bc, radiusPow_const]
  have hpos : 0 < m ^ Finsupp.degree e := pow_pos P.m0 _
  have := gaussNorm_le bc
  rw [le_div_iff₀ hpos] at this
  exact this

lemma isInvariantUnderPolydisc_pushedPoint (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsTranslationBall vk q x ε)
    (hfr : IsFractionSubalgebra A) : IsInvariantUnderPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m) q := by
  refine hWeightedBoundProperties.frac q P.radius_nonneg hb.1 ⟨fun _ _ => trivial, fun x' _ => ?_⟩ (P.isBoundedOnPolydisc_pushedPoint_of_mem hWeightedBoundProperties hA hB hb hfr)
  obtain ⟨a, ha, b, hb', hb0, hx⟩ := hfr x'
  exact ⟨a, ha, b, hb', (isUnitIn_top_iff (k := k) b).2 hb0, hx⟩

end PushHypotheses

lemma toFun_div_of_support_eq_top {w : SeminormPoint vk K} (ht : w.R = ⊤) (a b : K) (hb : b ≠ 0) : w.v (a / b) = w.v a / w.v b := by
  have e : w.v a = w.v (a / b) * w.v b := by
    rw [← toFun_mul_of_support_eq_top ht]
    field_simp
  rw [e]
  field_simp [(toFun_pos_of_support_eq_top ht hb).ne']

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
