import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RadiusGaussNormBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

noncomputable def quotientValue (q : PowerSeriesHom vk K σ) (η : SeminormPoint vk K) (m : ℝ) {A : Subalgebra vk.integer K} (hfr : IsFractionSubalgebra A) (x : K) : ℝ :=
  radiusGaussNorm q η m (Classical.choose (hfr x)) / radiusGaussNorm q η m (Classical.choose (Classical.choose_spec (hfr x)).2)

lemma exists_quotientValue_eq_div (q : PowerSeriesHom vk K σ) (η : SeminormPoint vk K) (m : ℝ) {A : Subalgebra vk.integer K} (hfr : IsFractionSubalgebra A) (x : K) :
    ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b ∧ quotientValue q η m hfr x = radiusGaussNorm q η m a / radiusGaussNorm q η m b := by
  obtain ⟨ha, hb⟩ := Classical.choose_spec (hfr x)
  obtain ⟨hb1, hb2, hb3⟩ := Classical.choose_spec hb
  exact ⟨_, ha, _, hb1, hb2, hb3, rfl⟩

lemma radiusGaussNorm_zero (q : PowerSeriesHom vk K σ) (η : SeminormPoint vk K) (m : ℝ) : radiusGaussNorm q η m 0 = 0 := by
  unfold radiusGaussNorm gaussNorm gaussNormTerm; simp [map_zero, toFun_zero]

namespace PushHypotheses
variable {q : PowerSeriesHom vk K σ} {η : SeminormPoint vk K} {A : Subalgebra vk.integer K} {h : K} {m : ℝ} (P : PushHypotheses q η A h m)
include P

lemma quotientValue_eq_div (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) {x a b : K} (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0)
    (hx : x = a / b) : quotientValue q η m hfr x = radiusGaussNorm q η m a / radiusGaussNorm q η m b := by
  obtain ⟨a', ha', b', hb', hb0', hx', he⟩ := exists_quotientValue_eq_div q η m hfr x
  rw [he]
  have key := (div_eq_div_iff hb0 hb0').1 (hx.symm.trans hx')
  have e := congrArg (radiusGaussNorm q η m) key
  rw [P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha hb', P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha' hb] at e
  rw [div_eq_div_iff (P.radiusGaussNorm_pos b' hb' hb0').ne' (P.radiusGaussNorm_pos b hb hb0).ne']
  linarith

lemma quotientValue_of_mem (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) {f : K} (hf : f ∈ A) : quotientValue q η m hfr f = radiusGaussNorm q η m f := by
  rw [P.quotientValue_eq_div hWeightedBoundProperties hfr hf (Subalgebra.one_mem _) one_ne_zero (div_one f).symm, P.radiusGaussNorm_one, div_one]

lemma quotientValue_nonneg (hfr : IsFractionSubalgebra A) (x : K) : 0 ≤ quotientValue q η m hfr x := by
  obtain ⟨a, ha, b, hb, -, -, he⟩ := exists_quotientValue_eq_div q η m hfr x
  rw [he]; exact div_nonneg (le_trans (η.nonneg a) (P.toFun_le_radiusGaussNorm a ha)) (le_trans (η.nonneg b) (P.toFun_le_radiusGaussNorm b hb))

noncomputable def pushedPoint (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) : SeminormPoint vk K where
  R := ⊤
  v := quotientValue q η m hfr
  junk := fun x hx => absurd trivial hx
  nonneg := P.quotientValue_nonneg hfr
  one := by rw [P.quotientValue_of_mem hWeightedBoundProperties hfr (Subalgebra.one_mem _), P.radiusGaussNorm_one]
  mul := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_quotientValue_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_quotientValue_eq_div q η m hfr y
    rw [ex, ey, P.quotientValue_eq_div hWeightedBoundProperties hfr (A.mul_mem ha ha') (A.mul_mem hb hb') (mul_ne_zero hb0 hb0')
      (by rw [hx, hy]; field_simp), P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha ha', P.radiusGaussNorm_mul hWeightedBoundProperties _ _ hb hb']
    field_simp
  add := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_quotientValue_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_quotientValue_eq_div q η m hfr y
    have pb := P.radiusGaussNorm_pos b hb hb0
    have pb' := P.radiusGaussNorm_pos b' hb' hb0'
    rw [ex, ey, P.quotientValue_eq_div hWeightedBoundProperties hfr (A.add_mem (A.mul_mem ha hb') (A.mul_mem ha' hb)) (A.mul_mem hb hb')
      (mul_ne_zero hb0 hb0') (by rw [hx, hy]; field_simp), P.radiusGaussNorm_mul hWeightedBoundProperties _ _ hb hb', div_le_iff₀ (mul_pos pb pb')]
    refine le_trans (P.radiusGaussNorm_add_le hWeightedBoundProperties _ _ (A.mul_mem ha hb') (A.mul_mem ha' hb)) (max_le ?_ ?_)
    · rw [P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha hb']
      calc radiusGaussNorm q η m a * radiusGaussNorm q η m b' = radiusGaussNorm q η m a / radiusGaussNorm q η m b * (radiusGaussNorm q η m b * radiusGaussNorm q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · rw [P.radiusGaussNorm_mul hWeightedBoundProperties _ _ ha' hb]
      calc radiusGaussNorm q η m a' * radiusGaussNorm q η m b = radiusGaussNorm q η m a' / radiusGaussNorm q η m b' * (radiusGaussNorm q η m b * radiusGaussNorm q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
  triv := by
    have hnu : ∀ c : k, radiusGaussNorm q η m (algebraMap k K c) = η.v (algebraMap k K c) := by
      intro c
      have hq : q (algebraMap k K c) = MvPowerSeries.C (algebraMap k K c) := by
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      unfold radiusGaussNorm
      rw [gaussNorm_eq_gaussNormTerm_of_forall_le (d₀ := 0) ?_, P.gaussNormTerm_zero]
      intro d
      rw [P.gaussNormTerm_zero]
      by_cases hd : d = 0
      · subst hd; rw [P.gaussNormTerm_zero]
      · classical
        unfold gaussNormTerm; rw [hq, MvPowerSeries.coeff_C, if_neg hd, toFun_zero, zero_mul]; exact η.nonneg _
    have hv : ∀ c : k, quotientValue q η m hfr (algebraMap k K c) = η.v (algebraMap k K c) := by
      intro c
      rcases le_total (vk c) 1 with hc | hc
      · have hm : algebraMap k K c ∈ A := A.algebraMap_mem (⟨c, hc⟩ : vk.integer)
        rw [P.quotientValue_of_mem hWeightedBoundProperties hfr hm, hnu]
      · have hc0 : c ≠ 0 := by rintro rfl; simp at hc
        have hci : vk c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hc
        have hm : algebraMap k K c⁻¹ ∈ A := A.algebraMap_mem (⟨c⁻¹, hci⟩ : vk.integer)
        have hne : algebraMap k K c⁻¹ ≠ 0 := by simpa using hc0
        have e : η.v (algebraMap k K c) * η.v (algebraMap k K c⁻¹) = 1 := by
          rw [← toFun_mul_of_support_eq_top P.top, ← map_mul, mul_inv_cancel₀ hc0, map_one, η.one]
        have e0 : η.v (algebraMap k K c⁻¹) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at e; exact zero_ne_one e
        rw [P.quotientValue_eq_div hWeightedBoundProperties hfr (Subalgebra.one_mem _) hm hne (by rw [map_inv₀, one_div, inv_inv]), P.radiusGaussNorm_one, hnu,
          eq_comm, eq_div_iff e0]
        exact e
    rcases η.triv with h | h
    · left; intro c; rw [hv, h]
    · right; intro c hc; rw [hv, h c hc]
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
lemma pushedPoint_toFun (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite σ] (hfr : IsFractionSubalgebra A) (x : K) : (P.pushedPoint hWeightedBoundProperties hfr).v x = quotientValue q η m hfr x := rfl

end PushHypotheses
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
