import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.BlowupChartGenerators

open Polynomial Resolution

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

theorem radicalInv_mul_radical : ci.radicalInv * ci.radical = 1 := by
  unfold BlowupChartData.radicalInv BlowupChartData.radical
  rw [IsLocalization.mk'_spec, _root_.map_one]

theorem radical_mul_radicalInv : ci.radical * ci.radicalInv = 1 := by rw [mul_comm, radicalInv_mul_radical]

theorem radical_isUnit : IsUnit ci.radical := ⟨⟨ci.radical, ci.radicalInv, radical_mul_radicalInv ci, radicalInv_mul_radical ci⟩, rfl⟩

theorem radicalZpow_neg_natCast (n : ℕ) : ci.radicalZpow (-(n : ℤ)) = ci.radicalInv ^ n := by
  unfold BlowupChartData.radicalZpow
  split_ifs with h
  · have : n = 0 := by omega
    subst this
    simp
  · congr 1
    omega

theorem ι_eq_algebraMap (f : M) : ci.toAdjoinRadicalAway f = algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.of ci.radicalPolynomial f) := by
  unfold BlowupChartData.toAdjoinRadicalAway
  rw [IsScalarTower.algebraMap_apply M ci.AdjoinRadical ci.AdjoinRadicalAway]
  rfl

theorem adjoinRoot_root_pow : (AdjoinRoot.root ci.radicalPolynomial) ^ (ci.denominator * ci.exponent) = AdjoinRoot.of ci.radicalPolynomial ci.radicand := by
  have h := AdjoinRoot.eval₂_root ci.radicalPolynomial
  unfold BlowupChartData.radicalPolynomial at h
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.mp h

theorem radical_pow : ci.radical ^ (ci.denominator * ci.exponent) = ci.toAdjoinRadicalAway ci.radicand := by
  rw [ι_eq_algebraMap, ← adjoinRoot_root_pow, _root_.map_pow]
  rfl

theorem eq_zero_of_leibniz_of_ι {B : Type*} [CommRing B] (τ : ci.AdjoinRadicalAway →+* B) (E : ci.AdjoinRadicalAway → B)
    (hadd : ∀ x y, E (x + y) = E x + E y) (hmul : ∀ x y, E (x * y) = τ x * E y + τ y * E x)
    (hM : ∀ m, E (ci.toAdjoinRadicalAway m) = 0) (hwN : IsUnit ((ci.denominator * ci.exponent : ℕ) : B)) (hpos : 1 ≤ ci.denominator * ci.exponent) :
    ∀ x, E x = 0 := by
  have hs : IsUnit (τ ci.radical) := (radical_isUnit ci).map τ
  have hpow : ∀ n : ℕ, E (ci.radical ^ (n + 1)) = ((n + 1 : ℕ) : B) * τ ci.radical ^ n * E ci.radical := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, hmul, ih, _root_.map_pow]
      push_cast
      ring
  have hEs : E ci.radical = 0 := by
    have h1 := hpow (ci.denominator * ci.exponent - 1)
    rw [Nat.sub_add_cancel hpos, radical_pow, hM] at h1
    have h2 : IsUnit (((ci.denominator * ci.exponent : ℕ) : B) * τ ci.radical ^ (ci.denominator * ci.exponent - 1)) := hwN.mul (hs.pow _)
    exact (h2.mul_right_eq_zero).mp h1.symm
  have hE0 : E 0 = 0 := by
    have := hM 0
    rwa [_root_.map_zero] at this
  have hMs : ∀ y : ci.AdjoinRadical, E (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway y) = 0 := by
    intro y
    induction y using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [_root_.map_add, _root_.map_add, hadd, hp, hq, add_zero]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_mul, hmul, AdjoinRoot.mk_C, ← ι_eq_algebraMap, hM]
        rw [_root_.map_pow, AdjoinRoot.mk_X, _root_.map_pow]
        rcases n with _ | n
        · simp only [pow_zero]
          rw [← _root_.map_one ci.toAdjoinRadicalAway, hM]
          ring
        · rw [show algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.root ci.radicalPolynomial) = ci.radical from rfl, hpow, hEs]
          ring
  intro x
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial)) x
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hb
  have h := IsLocalization.mk'_spec ci.AdjoinRadicalAway a ⟨_, hb⟩
  have h1 := congrArg E h
  rw [hmul, hMs, hMs, mul_zero, zero_add] at h1
  have hu : IsUnit (τ (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.root ci.radicalPolynomial ^ n))) := by
    rw [_root_.map_pow, _root_.map_pow]
    exact hs.pow n
  exact (hu.mul_right_eq_zero).mp h1

theorem ι_mul_radicalInv_pow_mem_of_generator (g : M) (n : ℕ) (h : (g, n) ∈ ci.idealGens) : ci.toAdjoinRadicalAway g * ci.radicalInv ^ n ∈ ci.chartRing := by
  rw [← radicalZpow_neg_natCast]
  exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨(g, n), h, rfl⟩)

theorem mul_radicalInv_pow_mem_of_le (n : ℕ) (y : ci.AdjoinRadicalAway) (hy : y * ci.radicalInv ^ n ∈ ci.chartRing) (m : ℕ) (hm : m ≤ n) :
    y * ci.radicalInv ^ m ∈ ci.chartRing := by
  have : y * ci.radicalInv ^ m = y * ci.radicalInv ^ n * ci.radical ^ (n - m) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, mul_assoc, ← mul_pow, radicalInv_mul_radical, one_pow,
      mul_one]
  rw [this]
  exact Subalgebra.mul_mem _ hy (Subalgebra.pow_mem _ (BlowupChartData.radical_mem_chartRing ci) _)

theorem ι_prod_mul_radicalInv_pow_mem (hw : 1 ≤ ci.denominator) : ∀ (l : List (M × ℚ)), (∀ p ∈ l, p ∈ ci.reesGens) →
    ∀ n : ℕ, (n : ℚ) / ci.denominator ≤ (l.map Prod.snd).sum →
      ci.toAdjoinRadicalAway (l.map Prod.fst).prod * ci.radicalInv ^ n ∈ ci.chartRing
  | [], _, n, hn => by
    have hw' : (0 : ℚ) < ci.denominator := by exact_mod_cast hw
    have : (n : ℚ) ≤ 0 := by
      simp only [List.map_nil, List.sum_nil] at hn
      rwa [div_le_iff₀ hw', zero_mul] at hn
    have : n = 0 := by exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    subst this
    simp only [List.map_nil, List.prod_nil, _root_.map_one, pow_zero, mul_one]
    exact Subalgebra.one_mem _
  | p :: l, hl, n, hn => by
    have hw' : (0 : ℚ) < ci.denominator := by exact_mod_cast hw
    obtain ⟨g, np, hgn, rfl⟩ := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, q ∈ ci.reesGens := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hnn : 0 ≤ (l.map Prod.snd).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨g', n', _, rfl⟩ := hl' q hq
      positivity
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hn ⊢
    rw [_root_.map_mul]
    rcases le_or_gt np n with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hd : (d : ℚ) / ci.denominator ≤ (l.map Prod.snd).sum := by
        push_cast at hn
        rw [add_div] at hn
        linarith
      have := Subalgebra.mul_mem _ (ι_mul_radicalInv_pow_mem_of_generator ci g np hgn) (ι_prod_mul_radicalInv_pow_mem hw l hl' d hd)
      convert this using 1
      rw [pow_add]
      ring
    · have h0 := ι_prod_mul_radicalInv_pow_mem hw l hl' 0 (by simpa using hnn)
      rw [pow_zero, mul_one] at h0
      have := Subalgebra.mul_mem _ (ι_mul_radicalInv_pow_mem_of_generator ci g np hgn) h0
      have h2 := mul_radicalInv_pow_mem_of_le ci np (ci.toAdjoinRadicalAway g * ci.toAdjoinRadicalAway (l.map Prod.fst).prod) (by
        convert this using 1; ring) n h.le
      exact h2

theorem ι_mul_radicalInv_pow_mem_of_mem_Jr (hw : 1 ≤ ci.denominator) (n : ℕ) (y : M) (hy : y ∈ ci.reesIdeal ((n : ℚ) / ci.denominator)) :
    ci.toAdjoinRadicalAway y * ci.radicalInv ^ n ∈ ci.chartRing := by
  unfold BlowupChartData.reesIdeal reesOfGens at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hs, rfl⟩ := hx
    exact ι_prod_mul_radicalInv_pow_mem ci hw l hl n hs
  | zero => simp only [_root_.map_zero, zero_mul]; exact Subalgebra.zero_mem _
  | add x z _ _ hx hz => rw [_root_.map_add, add_mul]; exact Subalgebra.add_mem _ hx hz
  | smul a x _ hx =>
    rw [smul_eq_mul, _root_.map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) hx

theorem eval₂_poly {B : Type*} [CommRing B] (g : M →+* B) (x : B) :
    ci.radicalPolynomial.eval₂ g x = x ^ (ci.denominator * ci.exponent) - g ci.radicand := by
  unfold BlowupChartData.radicalPolynomial
  rw [eval₂_sub, eval₂_X_pow, eval₂_C]

theorem chartBasis_castAdd (l : Fin ci.numContacts) (i : Fin r) :
    ci.chartBasis (Fin.castAdd ci.complementRank l) i = ci.radical ^ ci.scaledWeight l * ci.toAdjoinRadicalAway (ci.transversalField l i) := by
  unfold BlowupChartData.chartBasis
  rw [Fin.addCases_left]

theorem chartBasis_natAdd (t : Fin ci.complementRank) (i : Fin r) :
    ci.chartBasis (Fin.natAdd ci.numContacts t) i = ci.toAdjoinRadicalAway (ci.β t i) := by
  unfold BlowupChartData.chartBasis
  rw [Fin.addCases_right]

end Foliation.AllRanks.Resolution.BlowupChartGenerators
