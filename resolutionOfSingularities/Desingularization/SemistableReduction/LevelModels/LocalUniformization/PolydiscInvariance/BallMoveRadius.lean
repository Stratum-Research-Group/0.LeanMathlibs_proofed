import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExistenceGaussPointOfBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_pow_le_of_mul_pow_le_one {a v r r' : ℝ} {n j : ℕ} (ha : 0 ≤ a) (hv0 : 0 < v) (hv1 : v ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr'0 : 0 ≤ r') (hr' : r' ≤ r * v ^ 2) (hn : 1 ≤ n) (hj : j ≤ n) (hav : a * v ^ (n + j) ≤ 1) :
    a * r' ^ n ≤ r := by
  have h1 : r' ^ n ≤ (r * v ^ 2) ^ n := pow_le_pow_left₀ hr'0 hr' n
  have h2 : (v ^ 2) ^ n = v ^ (n - j) * v ^ (n + j) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  calc a * r' ^ n ≤ a * (r * v ^ 2) ^ n := mul_le_mul_of_nonneg_left h1 ha
    _ = (a * v ^ (n + j)) * (r ^ n * v ^ (n - j)) := by rw [mul_pow, h2]; ring
    _ ≤ 1 * (r ^ n * v ^ (n - j)) := mul_le_mul_of_nonneg_right hav (by positivity)
    _ ≤ r ^ n := by rw [one_mul]; exact mul_le_of_le_one_right (pow_nonneg hr0 n) (pow_le_one₀ hv0.le hv1)
    _ ≤ r := pow_le_of_le_one hr0 hr1 (by omega)

theorem toFun_pos_of_isUnitIn (w : SeminormPoint vk K) {h : K} (hU : IsUnitIn w.R h) : 0 < w.v h := by
  rcases (w.nonneg h).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd ((w.supp h hU.1).1 h1.symm) (not_not.2 hU)

theorem mem_support_and_mul_pow_le_one_of_pow_mul_mem {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hcen : w.HasCenter R) {h : K} (hU : IsUnitIn w.R h) {c : K} (n : ℕ)
    (hc : h ^ n * c ∈ R) : c ∈ w.R ∧ w.v c * w.v h ^ n ≤ 1 := by
  have hmem : c ∈ w.R := by
    have e1 : c = h ^ n * c * h⁻¹ ^ n := by
      rw [mul_comm (h ^ _), mul_assoc, ← mul_pow, mul_inv_cancel₀ hU.2.1, one_pow, mul_one]
    rw [e1]; exact w.R.mul_mem (hcen.1 hc) (w.R.pow_mem hU.2.2 _)
  refine ⟨hmem, ?_⟩
  have e := (hcen.2 _ hc).1
  rwa [w.mul _ (w.R.pow_mem hU.1 _) _ hmem, toFun_pow w hU.1, mul_comm] at e

variable (vk)

theorem preservesRadius_of_isBall_of_isMove (hWeightedBoundProperties : WeightedBoundProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [Finite σ'] (w : SeminormPoint vk K) (q : PowerSeriesHom vk K σ) (x : σ → K) (ε : σ → Bool) (q' : PowerSeriesHom vk K σ')
    (R : Subalgebra vk.integer K) (h : K) (r r' : ℝ), IsTranslationBall vk q x ε → IsDeformationMap q' → w.HasCenter R → h ∈ R → IsUnitIn w.R h →
    (∀ i, x i ∈ R ∧ (ε i = true → h / x i ∈ R)) → MapsCoeffsInto (rescaleBy (fun _ => h) q') R → 0 ≤ r' → r ≤ 1 → r' ≤ r * w.v h ^ 2 →
    IsInvariantUnderPolydisc w (fun _ => r) q → IsInvariantUnderPolydisc w (fun _ => r') q' := by
  intro K _ _ σ σ' _ _ w q x ε q' R h r r' hb hq' hcen hh hU hxR hkeep hr'0 hr1 hr' hfix
  classical
  have hv0 := toFun_pos_of_isUnitIn w hU
  have hv1 : w.v h ≤ 1 := (hcen.2 h hh).1
  have hr0 : 0 ≤ r := by
    by_contra hn; push_neg at hn
    have : r * w.v h ^ 2 < 0 := mul_neg_of_neg_of_pos hn (by positivity)
    linarith
  let g : σ → MvPowerSeries σ' K := fun i =>
    if ε i then (q' (x i) - MvPowerSeries.C (x i)) * MvPowerSeries.C (x i)⁻¹ else q' (x i) - MvPowerSeries.C (x i)
  have hg0 : ∀ i, constantCoeff (g i) = 0 := by
    intro i; simp only [g]; split_ifs <;> simp [hq' (x i)]
  have htr : ∀ i, q' (x i) = if ε i then MvPowerSeries.C (x i) * (1 + MvPowerSeries.C 1 * g i)
      else MvPowerSeries.C (x i) + MvPowerSeries.C 1 * g i := by
    intro i; simp only [g]; split_ifs with he
    · have hx0 := hb.2.2.2.2 i he
      rw [map_one, one_mul, mul_add, mul_one, mul_comm (q' (x i) - _), ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hx0, map_one, one_mul, add_sub_cancel]
    · rw [map_one, one_mul, add_sub_cancel]
  have hsep : IsSeparablyGenerated vk (Sum.elim x (Empty.elim : Empty → K)) := fun f => by
    have := hb.2.1 f
    have e : Set.range (Empty.elim : Empty → K) = ∅ := Set.range_eq_empty _
    rwa [Set.Sum.elim_range, e, Set.union_empty]
  have hfac := hPowerSeriesExtensionProperties.fac q q' x ε (Empty.elim : Empty → K) 1 g hb.1 hq' hsep hb.2.2.2.1 (fun b => b.elim) hg0 htr
  have bdg : ∀ i, IsBoundedOnPolydisc w (fun _ => r') (g i) r := by
    intro i
    refine ⟨fun d => ?_, fun d => ?_⟩ <;> by_cases hd : d = 0
    · rw [hd, coeff_zero_eq_constantCoeff_apply, hg0]; exact w.R.zero_mem
    · have hk : h ^ Finsupp.degree d * coeff d (q' (x i)) ∈ R := by
        have := hkeep _ (hxR i).1 d
        simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree] at this
        exact this
      simp only [g]; split_ifs with he
      · rw [coeff_mul_C, map_sub, coeff_C, if_neg hd, sub_zero]
        have hk' : h ^ (Finsupp.degree d + 1) * (coeff d (q' (x i)) * (x i)⁻¹) ∈ R := by
          have e : h ^ (Finsupp.degree d + 1) * (coeff d (q' (x i)) * (x i)⁻¹) =
              h ^ Finsupp.degree d * coeff d (q' (x i)) * (h / x i) := by rw [pow_succ]; ring
          rw [e]; exact R.mul_mem hk ((hxR i).2 he)
        exact (mem_support_and_mul_pow_le_one_of_pow_mul_mem hcen hU _ hk').1
      · rw [map_sub, coeff_C, if_neg hd, sub_zero]
        exact (mem_support_and_mul_pow_le_one_of_pow_mul_mem hcen hU _ hk).1
    · rw [hd, coeff_zero_eq_constantCoeff_apply, hg0, toFun_zero, zero_mul]; exact hr0
    · have hn : 1 ≤ Finsupp.degree d := by
        rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]; exact hd
      have hk : h ^ Finsupp.degree d * coeff d (q' (x i)) ∈ R := by
        have := hkeep _ (hxR i).1 d
        simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree] at this
        exact this
      rw [radiusPow_const]
      simp only [g]; split_ifs with he
      · rw [coeff_mul_C, map_sub, coeff_C, if_neg hd, sub_zero]
        have hk' : h ^ (Finsupp.degree d + 1) * (coeff d (q' (x i)) * (x i)⁻¹) ∈ R := by
          have e : h ^ (Finsupp.degree d + 1) * (coeff d (q' (x i)) * (x i)⁻¹) =
              h ^ Finsupp.degree d * coeff d (q' (x i)) * (h / x i) := by rw [pow_succ]; ring
          rw [e]; exact R.mul_mem hk ((hxR i).2 he)
        exact mul_pow_le_of_mul_pow_le_one (w.nonneg _) hv0 hv1 hr0 hr1 hr'0 hr' hn hn (mem_support_and_mul_pow_le_one_of_pow_mul_mem hcen hU _ hk').2
      · rw [map_sub, coeff_C, if_neg hd, sub_zero]
        have := (mem_support_and_mul_pow_le_one_of_pow_mul_mem hcen hU _ hk).2
        rw [← add_zero (Finsupp.degree d)] at this
        exact mul_pow_le_of_mul_pow_le_one (w.nonneg _) hv0 hv1 hr0 hr1 hr'0 hr' hn (Nat.zero_le _) this
  intro f hf
  rw [hfac f]
  exact hWeightedBoundProperties.subst (fun _ => hr0) (fun _ => hr'0) (hfix f hf) (fun i => ⟨hg0 i, bdg i⟩)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
