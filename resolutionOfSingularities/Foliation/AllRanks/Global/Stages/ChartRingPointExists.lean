import Foliation.AllRanks.Global.Stages.ChartDataNearPrime
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverLemmas

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

universe u

theorem radicalZpow_neg_mul_radical_pow' {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (n : ℕ) :
    ci.radicalZpow (-(n : ℤ)) * ci.radical ^ n = 1 := by
  have hinv : ci.radicalInv * ci.radical = 1 := by
    unfold BlowupChartData.radicalInv BlowupChartData.radical
    rw [IsLocalization.mk'_spec, _root_.map_one]
  unfold BlowupChartData.radicalZpow
  split_ifs with h0
  · have : n = 0 := by omega
    subst this
    simp
  · have e : (-(-(n : ℤ))).toNat = n := by omega
    rw [e, ← mul_pow, hinv, one_pow]

theorem exists_chartRing_hom_of_root {L : Type u} [CommRing L] [IsDomain L] [IsIntegrallyClosed L]
    {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (φ : M →+* L)
    (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hSJ : ∀ q ∈ ci.idealGens, 0 < q.2 ∧ ∃ m : ℕ, ci.exponent * ci.denominator = m * q.2)
    (hφJ : ∀ f ∈ ci.reesIdeal ci.exponent, φ f ∈ Ideal.span {φ ci.radicand})
    (y : L) (hy : y ^ (ci.denominator * ci.exponent) = φ ci.radicand) (hF0 : φ ci.radicand ≠ 0) :
    ∃ π1 : ci.chartRing →+* L, (∀ f, π1 (algebraMap M ci.chartRing f) = φ f) ∧ π1 ci.radicalInChart = y ∧
      ∀ (m : ci.chartRing) (f : M), (m : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway f * ci.radicalZpow (-(ci.denominator : ℤ)) → φ f = 0 → π1 m = 0 := by
  classical
  have hinj : Function.Injective (algebraMap L (FractionRing L)) := IsFractionRing.injective L (FractionRing L)
  have hwN : ci.denominator * ci.exponent ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hF0
    rw [← hy, zero_pow hwN]
  have hev : ci.radicalPolynomial.eval₂ φ y = 0 := by
    unfold BlowupChartData.radicalPolynomial
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hy, sub_self]
  let ψs : ci.AdjoinRadical →+* L := AdjoinRoot.lift φ y hev
  have hψs_root : ψs (AdjoinRoot.root ci.radicalPolynomial) = y := AdjoinRoot.lift_root hev
  have hψs_of : ∀ f, ψs (AdjoinRoot.of ci.radicalPolynomial f) = φ f := fun f => AdjoinRoot.lift_of hev
  have hyK : IsUnit (((algebraMap L (FractionRing L)).comp ψs) (AdjoinRoot.root ci.radicalPolynomial)) := by
    rw [RingHom.comp_apply, hψs_root]
    exact isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero_iff _ hinj).mpr hy0)
  let ψL : ci.AdjoinRadicalAway →+* FractionRing L := IsLocalization.Away.lift (AdjoinRoot.root ci.radicalPolynomial) hyK
  have hψL : ∀ x : ci.AdjoinRadical, ψL (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway x) = algebraMap L (FractionRing L) (ψs x) := fun x =>
    IsLocalization.lift_eq _ _
  have hψι : ∀ f, ψL (ci.toAdjoinRadicalAway f) = algebraMap L (FractionRing L) (φ f) := by
    intro f
    show ψL (algebraMap M ci.AdjoinRadicalAway f) = _
    rw [IsScalarTower.algebraMap_apply M ci.AdjoinRadical ci.AdjoinRadicalAway, hψL, AdjoinRoot.algebraMap_eq, hψs_of]
  have hψs : ψL ci.radical = algebraMap L (FractionRing L) y := by
    show ψL (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway _) = _
    rw [hψL, hψs_root]
  have hspow : ∀ n : ℕ, ψL (ci.radicalZpow (-(n : ℤ))) * (algebraMap L (FractionRing L) y) ^ n = 1 := by
    intro n
    rw [← hψs, ← _root_.map_pow, ← _root_.map_mul, radicalZpow_neg_mul_radical_pow', _root_.map_one]
  have key : ∀ x ∈ ci.chartRing, ψL x ∈ (algebraMap L (FractionRing L)).range := by
    intro x hx
    have hx' : x ∈ Algebra.adjoin M ({ci.radical} ∪ {y | ∃ q ∈ ci.idealGens, y = ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))}) := hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨q, hq, rfl⟩
      · rw [Set.mem_singleton_iff.mp hx, hψs]
        exact ⟨y, rfl⟩
      · obtain ⟨hn0, m, hm⟩ := hSJ q hq
        have hm0 : m ≠ 0 := by
          rintro rfl
          rw [zero_mul] at hm
          exact (Nat.mul_ne_zero (by omega) (by omega) : ci.exponent * ci.denominator ≠ 0) hm
        have hw0 : (ci.denominator : ℚ) ≠ 0 := by
          have : (1 : ℚ) ≤ ci.denominator := by exact_mod_cast hw
          linarith
        have hgm : q.1 ^ m ∈ ci.reesIdeal ci.exponent := by
          unfold BlowupChartData.reesIdeal reesOfGens
          apply Ideal.subset_span
          refine ⟨List.replicate m (q.1, (q.2 : ℚ) / ci.denominator), ?_, ?_, ?_⟩
          · intro p hp
            rw [List.eq_of_mem_replicate hp]
            exact ⟨q.1, q.2, hq, rfl⟩
          · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
            have h1 : ((m : ℚ) * ((q.2 : ℚ) / ci.denominator)) = ci.exponent := by
              rw [← mul_div_assoc, div_eq_iff hw0]
              exact_mod_cast hm.symm
            exact h1.symm.le
          · rw [List.map_replicate, List.prod_replicate]
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hφJ _ hgm)
        set Y := algebraMap L (FractionRing L) y with hY
        set z := ψL (ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))) with hz
        have hzY : z * Y ^ q.2 = algebraMap L (FractionRing L) (φ q.1) := by
          rw [hz, _root_.map_mul, mul_assoc, hspow, mul_one, hψι]
        have hYF : Y ^ (m * q.2) = algebraMap L (FractionRing L) (φ ci.radicand) := by
          rw [← hm, mul_comm ci.exponent, hY, ← _root_.map_pow, hy]
        have hA : algebraMap L (FractionRing L) (φ ci.radicand) ≠ 0 := (_root_.map_ne_zero_iff _ hinj).mpr hF0
        have hzm : z ^ m = algebraMap L (FractionRing L) c := by
          apply mul_right_cancel₀ hA
          calc z ^ m * algebraMap L (FractionRing L) (φ ci.radicand) = (z * Y ^ q.2) ^ m := by
                rw [← hYF, pow_mul', ← mul_pow]
            _ = algebraMap L (FractionRing L) c * algebraMap L (FractionRing L) (φ ci.radicand) := by
                rw [hzY, ← _root_.map_pow, ← _root_.map_pow, ← hc, _root_.map_mul]
        have hint : IsIntegral L z := by
          refine ⟨X ^ m - Polynomial.C c, Polynomial.monic_X_pow_sub_C c hm0, ?_⟩
          rw [eval₂_sub, eval₂_X_pow, eval₂_C, hzm, sub_self]
        obtain ⟨t, ht⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hint
        exact ⟨t, ht⟩
    | algebraMap r => exact ⟨φ r, (hψι r).symm⟩
    | add x x' _ _ hx hx' =>
      rw [_root_.map_add]
      exact Subring.add_mem _ hx hx'
    | mul x x' _ _ hx hx' =>
      rw [_root_.map_mul]
      exact Subring.mul_mem _ hx hx'
  let f1 : ci.chartRing →+* FractionRing L := ψL.comp ci.chartRing.val.toRingHom
  have hf1 : ∀ m, f1 m ∈ (algebraMap L (FractionRing L)).range := fun m => key m m.2
  let e : L ≃+* (algebraMap L (FractionRing L)).range := RingEquiv.ofBijective (algebraMap L (FractionRing L)).rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), (algebraMap L (FractionRing L)).rangeRestrict_surjective⟩
  let π1 : ci.chartRing →+* L := e.symm.toRingHom.comp (f1.codRestrict _ hf1)
  have hπ1 : ∀ m, algebraMap L (FractionRing L) (π1 m) = ψL (m : ci.AdjoinRadicalAway) := by
    intro m
    have h := e.apply_symm_apply (f1.codRestrict _ hf1 m)
    exact congrArg Subtype.val h
  refine ⟨π1, fun f => hinj ?_, hinj ?_, fun m f hm hf => hinj ?_⟩
  · rw [hπ1]
    exact hψι f
  · rw [hπ1]
    exact hψs
  · rw [hπ1, _root_.map_zero, hm, _root_.map_mul, hψι, hf, _root_.map_zero, zero_mul]

end Foliation.AllRanks.Global.Stages

end
