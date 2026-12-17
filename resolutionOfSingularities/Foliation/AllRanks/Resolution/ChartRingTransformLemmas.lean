import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

namespace BlowupChartTransforms

lemma radicalInv_mul_radical : ci.radicalInv * ci.radical = 1 := by
  unfold BlowupChartData.radical BlowupChartData.radicalInv
  rw [IsLocalization.mk'_spec]
  exact _root_.map_one _

lemma radical_mul_radicalInv : ci.radical * ci.radicalInv = 1 := by rw [mul_comm]; exact radicalInv_mul_radical ci

def chartVarUnit : ci.AdjoinRadicalAwayˣ := ⟨ci.radical, ci.radicalInv, radical_mul_radicalInv ci, radicalInv_mul_radical ci⟩

lemma radicalZpow_natCast (k : ℕ) : ci.radicalZpow (k : ℤ) = ci.radical ^ k := by
  unfold BlowupChartData.radicalZpow
  simp

lemma radicalZpow_neg_natCast (k : ℕ) : ci.radicalZpow (-(k : ℤ)) = ci.radicalInv ^ k := by
  unfold BlowupChartData.radicalZpow
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [if_neg (by omega)]
    simp

lemma radicalZpow_eq_chartVarUnit_zpow (n : ℤ) : ci.radicalZpow n = ((chartVarUnit ci ^ n : ci.AdjoinRadicalAwayˣ) : ci.AdjoinRadicalAway) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [radicalZpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  · rw [radicalZpow_neg_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; rfl

lemma radicalZpow_add (m n : ℤ) : ci.radicalZpow (m + n) = ci.radicalZpow m * ci.radicalZpow n := by
  rw [radicalZpow_eq_chartVarUnit_zpow, radicalZpow_eq_chartVarUnit_zpow, radicalZpow_eq_chartVarUnit_zpow, zpow_add, Units.val_mul]

lemma radicalZpow_zero : ci.radicalZpow 0 = 1 := by
  have := radicalZpow_natCast ci 0
  simpa using this

lemma radicalZpow_mul_radicalZpow_neg (n : ℤ) : ci.radicalZpow n * ci.radicalZpow (-n) = 1 := by
  rw [← radicalZpow_add, add_neg_cancel, radicalZpow_zero]

lemma radicalZpow_one : ci.radicalZpow 1 = ci.radical := by
  have := radicalZpow_natCast ci 1
  simpa using this

lemma radicalZpow_neg_one : ci.radicalZpow (-1) = ci.radicalInv := by
  have := radicalZpow_neg_natCast ci 1
  simpa using this

lemma isUnit_radical : IsUnit ci.radical := (chartVarUnit ci).isUnit

lemma isUnit_radicalZpow (n : ℤ) : IsUnit (ci.radicalZpow n) := by
  rw [radicalZpow_eq_chartVarUnit_zpow]; exact Units.isUnit _

lemma radicalZpow_mem_of_nonneg {n : ℤ} (hn : 0 ≤ n) : ci.radicalZpow n ∈ ci.chartRing := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [radicalZpow_natCast]
  exact pow_mem ci.radical_mem_chartRing k

lemma ι_mem (f : M) : ci.toAdjoinRadicalAway f ∈ ci.chartRing := ci.chartRing.algebraMap_mem f

lemma ι_apply (f : M) : ci.toAdjoinRadicalAway f = algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.of ci.radicalPolynomial f) := by
  unfold BlowupChartData.toAdjoinRadicalAway
  rw [IsScalarTower.algebraMap_apply M ci.AdjoinRadical ci.AdjoinRadicalAway, AdjoinRoot.algebraMap_eq]

lemma radical_pow : ci.radical ^ (ci.denominator * ci.exponent) = ci.toAdjoinRadicalAway ci.radicand := by
  have h : (AdjoinRoot.mk ci.radicalPolynomial) (X ^ (ci.denominator * ci.exponent) - C ci.radicand) = 0 := AdjoinRoot.mk_self
  rw [_root_.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  have h2 : AdjoinRoot.root ci.radicalPolynomial ^ (ci.denominator * ci.exponent) = AdjoinRoot.of ci.radicalPolynomial ci.radicand := sub_eq_zero.mp h
  rw [ι_apply, ← h2, _root_.map_pow]
  rfl

lemma ι_prod_mul_radicalZpow_neg_mem (hw : 1 ≤ ci.denominator) : ∀ (l : List (M × ℚ)) (n : ℤ), (∀ p ∈ l, p ∈ ci.reesGens) →
    (n : ℚ) / ci.denominator ≤ (l.map Prod.snd).sum →
    ci.toAdjoinRadicalAway (l.map Prod.fst).prod * ci.radicalZpow (-n) ∈ ci.chartRing := by
  have hw' : (0 : ℚ) < ci.denominator := by exact_mod_cast hw
  intro l
  induction l with
  | nil =>
    intro n _ hn
    simp only [List.map_nil, List.sum_nil, List.prod_nil, _root_.map_one, one_mul] at hn ⊢
    apply radicalZpow_mem_of_nonneg
    have : (n : ℚ) ≤ 0 := by
      have := (div_le_iff₀ hw').mp hn
      simpa using this
    have : n ≤ 0 := by exact_mod_cast this
    omega
  | cons p l ih =>
    intro n hl hn
    obtain ⟨g, m, hgm, hp⟩ := hl p (List.mem_cons_self ..)
    subst hp
    simp only [List.map_cons, List.prod_cons, List.sum_cons, _root_.map_mul] at hn ⊢
    have hsplit : ci.radicalZpow (-n) = ci.radicalZpow (-(m : ℤ)) * ci.radicalZpow (-(n - m)) := by
      rw [← radicalZpow_add]; congr 1; ring
    rw [hsplit]
    have h1 : ci.toAdjoinRadicalAway g * ci.radicalZpow (-(m : ℤ)) ∈ ci.chartRing :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨(g, m), hgm, rfl⟩)
    have h2 : ci.toAdjoinRadicalAway (l.map Prod.fst).prod * ci.radicalZpow (-(n - m)) ∈ ci.chartRing := by
      apply ih (n - m) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      push_cast
      rw [sub_div]
      linarith
    rw [show ci.toAdjoinRadicalAway g * ci.toAdjoinRadicalAway (l.map Prod.fst).prod * (ci.radicalZpow (-(m : ℤ)) * ci.radicalZpow (-(n - m)))
        = (ci.toAdjoinRadicalAway g * ci.radicalZpow (-(m : ℤ))) * (ci.toAdjoinRadicalAway (l.map Prod.fst).prod * ci.radicalZpow (-(n - m))) by ring]
    exact mul_mem h1 h2

lemma ι_mul_radicalZpow_neg_mem_of_mem_Jr (hw : 1 ≤ ci.denominator) {n : ℤ} {f : M} (hf : f ∈ ci.reesIdeal ((n : ℚ) / ci.denominator)) :
    ci.toAdjoinRadicalAway f * ci.radicalZpow (-n) ∈ ci.chartRing := by
  unfold BlowupChartData.reesIdeal reesOfGens at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, hsum, rfl⟩ := hy
    exact ι_prod_mul_radicalZpow_neg_mem ci hw l n hl hsum
  | zero => simp
  | add x y _ _ hx hy => rw [_root_.map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, _root_.map_mul, mul_assoc]
    exact mul_mem (ι_mem ci a) hx

lemma ι_mul_radicalZpow_neg_mem_of_mem_Jr_of_eq_mul (hw : 1 ≤ ci.denominator) {n : ℤ} {e : ℚ} (he : (n : ℚ) = ci.denominator * e) {f : M} (hf : f ∈ ci.reesIdeal e) :
    ci.toAdjoinRadicalAway f * ci.radicalZpow (-n) ∈ ci.chartRing := by
  apply ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw
  have hw' : (ci.denominator : ℚ) ≠ 0 := by have : (0:ℚ) < ci.denominator := by exact_mod_cast hw
                                            exact this.ne'
  rw [he, mul_div_cancel_left₀ _ hw']
  exact hf

end BlowupChartTransforms

end Foliation.AllRanks.Resolution

end
