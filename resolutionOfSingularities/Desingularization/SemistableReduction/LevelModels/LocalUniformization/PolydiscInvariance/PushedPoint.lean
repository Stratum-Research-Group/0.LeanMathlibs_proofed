import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RadiusGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.AlgebraMapSupport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

namespace PushSupportHypotheses
variable {q : PowerSeriesHom vk K σ} {η : SeminormPoint vk K} {A : Subalgebra vk.integer K} {h : K} {m : ℝ} (P : PushSupportHypotheses q η A h m)
include P

lemma quotientValue_div (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) {x a b : K} (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0)
    (hx : x = a / b) : quotientValue q η m hfr x = radiusGaussNorm q η m a / radiusGaussNorm q η m b := by
  obtain ⟨a', ha', b', hb', hb0', hx', he⟩ := exists_quotientValue_eq_div q η m hfr x
  rw [he]
  have key := (div_eq_div_iff hb0 hb0').1 (hx.symm.trans hx')
  have e := congrArg (radiusGaussNorm q η m) key
  rw [P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha hb', P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha' hb] at e
  rw [div_eq_div_iff (P.radiusGaussNorm_pos b' hb' hb0').ne' (P.radiusGaussNorm_pos b hb hb0).ne']
  linarith

lemma quotientValue_eq_radiusGaussNorm (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) {f : K} (hf : f ∈ A) : quotientValue q η m hfr f = radiusGaussNorm q η m f := by
  rw [P.quotientValue_div hWeightedBoundProperties hfr hf (Subalgebra.one_mem _) one_ne_zero (div_one f).symm, P.radiusGaussNorm_one, div_one]

lemma quotientValue_nonneg (hfr : IsFractionSubalgebra A) (x : K) : 0 ≤ quotientValue q η m hfr x := by
  obtain ⟨a, ha, b, hb, -, -, he⟩ := exists_quotientValue_eq_div q η m hfr x
  rw [he]
  exact div_nonneg (le_trans (η.nonneg a) (P.apply_le_radiusGaussNorm a ha)) (le_trans (η.nonneg b) (P.apply_le_radiusGaussNorm b hb))

lemma radiusGaussNorm_algebraMap (c : k) (hc : algebraMap k K c ∈ A) : radiusGaussNorm q η m (algebraMap k K c) = η.v (algebraMap k K c) := by
  classical
  refine le_antisymm (ciSup_le fun d => ?_) (P.apply_le_radiusGaussNorm _ hc)
  by_cases hd : d = 0
  · subst hd; rw [P.gaussNormTerm_zero]
  · have e : coeff d (q (algebraMap k K c)) = 0 := by
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C, if_neg hd]
    have h0 : η.v 0 = 0 := (η.supp 0 η.R.zero_mem).2 (fun h => h.2.1 rfl)
    unfold gaussNormTerm; rw [e, h0, zero_mul]; exact η.nonneg _

lemma quotientValue_algebraMap (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) (c : k) :
    quotientValue q η m hfr (algebraMap k K c) = η.v (algebraMap k K c) := by
  have hm : ∀ x : k, vk x ≤ 1 → algebraMap k K x ∈ A := fun x hx => by
    have h := A.algebraMap_mem (⟨x, hx⟩ : vk.integer)
    rw [IsScalarTower.algebraMap_apply vk.integer k K] at h
    exact h
  rcases le_total (vk c) 1 with h | h
  · rw [P.quotientValue_eq_radiusGaussNorm hWeightedBoundProperties hfr (hm c h), P.radiusGaussNorm_algebraMap c (hm c h)]
  · have hc0 : c ≠ 0 := by rintro rfl; simp at h
    have h' : vk c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
    have hne : algebraMap k K c⁻¹ ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 (inv_ne_zero hc0)
    rw [P.quotientValue_div hWeightedBoundProperties hfr (Subalgebra.one_mem _) (hm c⁻¹ h') hne (by rw [map_inv₀, one_div, inv_inv]), P.radiusGaussNorm_one,
      P.radiusGaussNorm_algebraMap c⁻¹ (hm c⁻¹ h')]
    have e : η.v (algebraMap k K c) * η.v (algebraMap k K c⁻¹) = 1 := by
      rw [← η.mul _ (η.algebraMap_mem_support c) _ (η.algebraMap_mem_support c⁻¹), ← map_mul, mul_inv_cancel₀ hc0, map_one, η.one]
    have hpos : η.v (algebraMap k K c⁻¹) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e; exact zero_ne_one e
    rw [eq_comm, eq_div_iff hpos]; exact e

noncomputable def pushedPoint (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) : SeminormPoint vk K where
  R := ⊤
  v := quotientValue q η m hfr
  junk := fun x hx => absurd trivial hx
  nonneg := P.quotientValue_nonneg hfr
  one := by rw [P.quotientValue_eq_radiusGaussNorm hWeightedBoundProperties hfr (Subalgebra.one_mem _), P.radiusGaussNorm_one]
  mul := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_quotientValue_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_quotientValue_eq_div q η m hfr y
    rw [ex, ey, P.quotientValue_div hWeightedBoundProperties hfr (A.mul_mem ha ha') (A.mul_mem hb hb') (mul_ne_zero hb0 hb0')
      (by rw [hx, hy]; field_simp), P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha ha', P.radiusGaussNorm_mul hWeightedBoundProperties _ _ hb hb']
    field_simp
  add := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_quotientValue_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_quotientValue_eq_div q η m hfr y
    have pb := P.radiusGaussNorm_pos b hb hb0
    have pb' := P.radiusGaussNorm_pos b' hb' hb0'
    rw [ex, ey, P.quotientValue_div hWeightedBoundProperties hfr (A.add_mem (A.mul_mem ha hb') (A.mul_mem ha' hb)) (A.mul_mem hb hb')
      (mul_ne_zero hb0 hb0') (by rw [hx, hy]; field_simp), P.radiusGaussNorm_mul hWeightedBoundProperties _ _ hb hb', div_le_iff₀ (mul_pos pb pb')]
    refine le_trans (P.radiusGaussNorm_add_le_max hWeightedBoundProperties _ _ (A.mul_mem ha hb') (A.mul_mem ha' hb)) (max_le ?_ ?_)
    · rw [P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha hb']
      calc radiusGaussNorm q η m a * radiusGaussNorm q η m b' = radiusGaussNorm q η m a / radiusGaussNorm q η m b * (radiusGaussNorm q η m b * radiusGaussNorm q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · rw [P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha' hb]
      calc radiusGaussNorm q η m a' * radiusGaussNorm q η m b = radiusGaussNorm q η m a' / radiusGaussNorm q η m b' * (radiusGaussNorm q η m b * radiusGaussNorm q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
  triv := by
    rcases η.triv with ht | ht
    · left; intro c; rw [P.quotientValue_algebraMap hWeightedBoundProperties hfr, ht]
    · right; intro c hc; rw [P.quotientValue_algebraMap hWeightedBoundProperties hfr, ht c hc]
  supp := by
    intro x _
    rw [isUnitIn_top_iff, not_not]
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_quotientValue_eq_div q η m hfr x
    rw [ex, div_eq_zero_iff, hx, div_eq_zero_iff]
    constructor
    · rintro (e | e)
      · left; by_contra hne; exact (P.radiusGaussNorm_pos a ha hne).ne' e
      · exact absurd e (P.radiusGaussNorm_pos b hb hb0).ne'
    · rintro (e | e)
      · left; rw [e, radiusGaussNorm_zero]
      · exact absurd e hb0

lemma pushedPoint_support (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) : (P.pushedPoint hWeightedBoundProperties hfr).R = ⊤ := rfl

lemma pushedPoint_apply (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) (x : K) : (P.pushedPoint hWeightedBoundProperties hfr).v x = quotientValue q η m hfr x := rfl

lemma isBoundedOnPolydisc_coeff (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsTranslationBall vk q x ε)
    (f : K) (hf : f ∈ A) (e : σ →₀ ℕ) :
    IsBoundedOnPolydisc η (fun _ => m) (q (coeff e (q f))) (radiusGaussNorm q η m f / m ^ Finsupp.degree e) := by
  have hρ : ∀ j : σ ⊕ σ, 0 ≤ Sum.elim (fun _ : σ => m) (fun _ : σ => m) j := fun j => by
    cases j <;> exact P.m0.le
  have s := hWeightedBoundProperties.subst (c := ballGroupLaw ε) P.radius_nonneg hρ (P.isBoundedOnPolydisc_radiusGaussNorm f hf)
    (fun i => ⟨constantCoeff_ballGroupLaw ε i, isBoundedOnPolydisc_ballGroupLaw hWeightedBoundProperties P.m0.le P.radius_le_one ε i⟩)
  rw [← composeExpansions_self_eq_subst_ballGroupLaw hA hB q x ε hb f] at s
  have := (hWeightedBoundProperties.dbl_iff (w := η) (ρ := fun _ : σ => m) (ρ' := fun _ : σ => m) q q).1 s
  refine ⟨fun d => (this d e).1, fun d => ?_⟩
  have hpos : 0 < m ^ Finsupp.degree e := pow_pos P.m0 _
  rw [le_div_iff₀ hpos, ← radiusPow_const]
  exact (this d e).2

lemma quotientValue_eq_gaussNorm (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) (g : K) (n : ℕ) (hn : h ^ n * g ∈ A) {t : ℝ}
    (hb : IsBoundedOnPolydisc η (fun _ => m) (q g) t) : quotientValue q η m hfr g = Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant.gaussNorm η (fun _ => m) (q g) := by
  have hn0 : h ^ n ≠ 0 := pow_ne_zero _ P.h_ne_zero
  have hhA : h ^ n ∈ A := A.pow_mem P.hA n
  rw [P.quotientValue_div hWeightedBoundProperties hfr hn hhA hn0 (by field_simp)]
  have e : radiusGaussNorm q η m (h ^ n * g) = radiusGaussNorm q η m (h ^ n) * Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant.gaussNorm η (fun _ => m) (q g) := by
    unfold radiusGaussNorm; rw [map_mul]; exact gaussNorm_mul hWeightedBoundProperties P.radius_nonneg (P.bd_one _ hhA) hb
  rw [e]; field_simp [(P.radiusGaussNorm_pos _ hhA hn0).ne']

lemma isBoundedOnPolydisc_pushedPoint (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsTranslationBall vk q x ε)
    (hfr : IsFractionSubalgebra A) (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m) (q f) ((P.pushedPoint hWeightedBoundProperties hfr).v f) := by
  refine ⟨fun d => trivial, fun e => ?_⟩
  rw [pushedPoint_apply, pushedPoint_apply, P.quotientValue_eq_radiusGaussNorm hWeightedBoundProperties hfr hf]
  have bc := P.isBoundedOnPolydisc_coeff hWeightedBoundProperties hA hB hb f hf e
  rw [P.quotientValue_eq_gaussNorm hWeightedBoundProperties hfr _ _ (P.pow_degree_mul_coeff_mem f hf e) bc, radiusPow_const]
  have hpos : 0 < m ^ Finsupp.degree e := pow_pos P.m0 _
  have := gaussNorm_le bc
  rw [le_div_iff₀ hpos] at this
  exact this

lemma isInvariantUnderPolydisc_pushedPoint (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) [Fintype σ] {x : σ → K} {ε : σ → Bool} (hb : IsTranslationBall vk q x ε)
    (hfr : IsFractionSubalgebra A) : IsInvariantUnderPolydisc (P.pushedPoint hWeightedBoundProperties hfr) (fun _ => m) q := by
  refine hWeightedBoundProperties.frac q P.radius_nonneg hb.1 ⟨fun _ _ => trivial, fun x' _ => ?_⟩ (P.isBoundedOnPolydisc_pushedPoint hWeightedBoundProperties hA hB hb hfr)
  obtain ⟨a, ha, b, hb', hb0, hx⟩ := hfr x'
  exact ⟨a, ha, b, hb', (isUnitIn_top_iff (k := k) b).2 hb0, hx⟩

end PushSupportHypotheses
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
