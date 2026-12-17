import Foliation.AllRanks.Resolution.DerivationsOnPolynomials
import Foliation.AllRanks.Resolution.ActionAndReesIdeals

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

section

lemma BlowupChartRing.radicalInv_mul_radical : ci.radicalInv * ci.radical = 1 := by
  unfold BlowupChartData.radical BlowupChartData.radicalInv
  rw [IsLocalization.mk'_spec]
  exact _root_.map_one _

lemma BlowupChartRing.radical_mul_radicalInv : ci.radical * ci.radicalInv = 1 := by rw [mul_comm]; exact radicalInv_mul_radical ci

def BlowupChartRing.chartVarUnit : ci.AdjoinRadicalAwayˣ := ⟨ci.radical, ci.radicalInv, radical_mul_radicalInv ci, radicalInv_mul_radical ci⟩

lemma BlowupChartRing.radicalZpow_natCast (k : ℕ) : ci.radicalZpow (k : ℤ) = ci.radical ^ k := by
  unfold BlowupChartData.radicalZpow
  simp

lemma BlowupChartRing.radicalZpow_neg_natCast (k : ℕ) : ci.radicalZpow (-(k : ℤ)) = ci.radicalInv ^ k := by
  unfold BlowupChartData.radicalZpow
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [if_neg (by omega)]
    simp

lemma BlowupChartRing.radicalZpow_eq_chartVarUnit_zpow (n : ℤ) : ci.radicalZpow n = ((chartVarUnit ci ^ n : ci.AdjoinRadicalAwayˣ) : ci.AdjoinRadicalAway) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [radicalZpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  · rw [radicalZpow_neg_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; rfl

lemma BlowupChartRing.radicalZpow_add (m n : ℤ) : ci.radicalZpow (m + n) = ci.radicalZpow m * ci.radicalZpow n := by
  rw [radicalZpow_eq_chartVarUnit_zpow, radicalZpow_eq_chartVarUnit_zpow, radicalZpow_eq_chartVarUnit_zpow, zpow_add, Units.val_mul]

lemma BlowupChartRing.radicalZpow_zero : ci.radicalZpow 0 = 1 := by
  have := radicalZpow_natCast ci 0
  simpa using this

lemma BlowupChartRing.radicalZpow_mul_radicalZpow_neg (n : ℤ) : ci.radicalZpow n * ci.radicalZpow (-n) = 1 := by
  rw [← radicalZpow_add, add_neg_cancel, radicalZpow_zero]

lemma BlowupChartRing.radicalZpow_one : ci.radicalZpow 1 = ci.radical := by
  have := radicalZpow_natCast ci 1
  simpa using this

lemma BlowupChartRing.radicalZpow_neg_one : ci.radicalZpow (-1) = ci.radicalInv := by
  have := radicalZpow_neg_natCast ci 1
  simpa using this

lemma BlowupChartRing.isUnit_radical : IsUnit ci.radical := (chartVarUnit ci).isUnit

lemma BlowupChartRing.isUnit_radicalZpow (n : ℤ) : IsUnit (ci.radicalZpow n) := by
  rw [radicalZpow_eq_chartVarUnit_zpow]; exact Units.isUnit _

lemma BlowupChartRing.radicalZpow_mem_of_nonneg {n : ℤ} (hn : 0 ≤ n) : ci.radicalZpow n ∈ ci.chartRing := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [radicalZpow_natCast]
  exact pow_mem ci.radical_mem_chartRing k

lemma BlowupChartRing.ι_mem (f : M) : ci.toAdjoinRadicalAway f ∈ ci.chartRing := ci.chartRing.algebraMap_mem f

lemma BlowupChartRing.ι_apply (f : M) : ci.toAdjoinRadicalAway f = algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.of ci.radicalPolynomial f) := by
  unfold BlowupChartData.toAdjoinRadicalAway
  rw [IsScalarTower.algebraMap_apply M ci.AdjoinRadical ci.AdjoinRadicalAway, AdjoinRoot.algebraMap_eq]

lemma BlowupChartRing.radical_pow : ci.radical ^ (ci.denominator * ci.exponent) = ci.toAdjoinRadicalAway ci.radicand := by
  have h : (AdjoinRoot.mk ci.radicalPolynomial) (X ^ (ci.denominator * ci.exponent) - C ci.radicand) = 0 := AdjoinRoot.mk_self
  rw [RingHom.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  have h2 : AdjoinRoot.root ci.radicalPolynomial ^ (ci.denominator * ci.exponent) = AdjoinRoot.of ci.radicalPolynomial ci.radicand := sub_eq_zero.mp h
  rw [ι_apply, ← h2, _root_.map_pow]
  rfl

lemma BlowupChartRing.ls_hom_ext {T : Type*} [CommRing T] (j k : ci.AdjoinRadicalAway →+* T) (h1 : ∀ f, j (ci.toAdjoinRadicalAway f) = k (ci.toAdjoinRadicalAway f))
    (h2 : j ci.radical = k ci.radical) : j = k := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial))
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    have := h1 a
    rw [ι_apply] at this
    simpa only [RingHom.comp_apply] using this
  · simpa only [RingHom.comp_apply, BlowupChartData.radical] using h2

def BlowupChartRing.dualNumberHomOfDer {A : Type*} [CommRing A] (D : IntDerivation A) : A →+* DualNumber A where
  toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma BlowupChartRing.dualNumberHomOfDer_snd {A : Type*} [CommRing A] (D : IntDerivation A) (a : A) : (dualNumberHomOfDer D a).snd = D a := by
  simp [dualNumberHomOfDer]

lemma BlowupChartRing.der_mul {A : Type*} [CommRing A] (D : IntDerivation A) (a b : A) : D (a * b) = a * D b + b * D a := by
  rw [Derivation.leibniz]; simp only [smul_eq_mul]

lemma BlowupChartRing.der_pow {A : Type*} [CommRing A] (D : IntDerivation A) (a : A) (n : ℕ) :
    D (a ^ n) = (n : A) * a ^ (n - 1) * D a := by
  rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; ring

lemma BlowupChartRing.der_one {A : Type*} [CommRing A] (D : IntDerivation A) : D 1 = 0 := D.map_one_eq_zero

lemma BlowupChartRing.der_natCast {A : Type*} [CommRing A] (D : IntDerivation A) (n : ℕ) : D (n : A) = 0 := D.map_natCast n

lemma BlowupChartRing.der_ext_of_ι_of_radical (D1 D2 : IntDerivation ci.AdjoinRadicalAway) (h1 : ∀ f, D1 (ci.toAdjoinRadicalAway f) = D2 (ci.toAdjoinRadicalAway f))
    (h2 : D1 ci.radical = D2 ci.radical) : D1 = D2 := by
  have hh : dualNumberHomOfDer D1 = dualNumberHomOfDer D2 := by
    apply ls_hom_ext ci
    · intro f; ext <;> simp [dualNumberHomOfDer, h1]
    · ext <;> simp [dualNumberHomOfDer, h2]
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [← dualNumberHomOfDer_snd D1, ← dualNumberHomOfDer_snd D2, hh]

lemma BlowupChartRing.natCast_mul_radical_pow_mul_der_radical (D : IntDerivation ci.AdjoinRadicalAway) :
    ((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway) * ci.radical ^ (ci.denominator * ci.exponent - 1) * D ci.radical = D (ci.toAdjoinRadicalAway ci.radicand) := by
  rw [← radical_pow, der_pow]

lemma BlowupChartRing.isUnit_natCast_wN (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent) :
    IsUnit ((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway) := by
  have h := (hu (ci.denominator * ci.exponent) (by positivity)).map ci.toAdjoinRadicalAway
  simpa using h

lemma BlowupChartRing.der_ext_of_ι (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (D1 D2 : IntDerivation ci.AdjoinRadicalAway) (h1 : ∀ f, D1 (ci.toAdjoinRadicalAway f) = D2 (ci.toAdjoinRadicalAway f)) : D1 = D2 := by
  apply der_ext_of_ι_of_radical ci D1 D2 h1
  have e1 := natCast_mul_radical_pow_mul_der_radical ci D1
  have e2 := natCast_mul_radical_pow_mul_der_radical ci D2
  rw [h1, ← e2] at e1
  have hU : IsUnit (((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway) * ci.radical ^ (ci.denominator * ci.exponent - 1)) :=
    (isUnit_natCast_wN ci hu hw hN).mul ((isUnit_radical ci).pow _)
  exact hU.mul_left_cancel e1

lemma BlowupChartRing.ι_prod_mul_radicalZpow_neg_mem (hw : 1 ≤ ci.denominator) : ∀ (l : List (M × ℚ)) (n : ℤ), (∀ p ∈ l, p ∈ ci.reesGens) →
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

lemma BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr (hw : 1 ≤ ci.denominator) {n : ℤ} {f : M} (hf : f ∈ ci.reesIdeal ((n : ℚ) / ci.denominator)) :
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

lemma BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr_of_eq_mul (hw : 1 ≤ ci.denominator) {n : ℤ} {e : ℚ} (he : (n : ℚ) = ci.denominator * e) {f : M} (hf : f ∈ ci.reesIdeal e) :
    ci.toAdjoinRadicalAway f * ci.radicalZpow (-n) ∈ ci.chartRing := by
  apply ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw
  have hw' : (ci.denominator : ℚ) ≠ 0 := by have : (0:ℚ) < ci.denominator := by exact_mod_cast hw
                                            exact this.ne'
  rw [he, mul_div_cancel_left₀ _ hw']
  exact hf

end

end Foliation.AllRanks.Resolution

end
