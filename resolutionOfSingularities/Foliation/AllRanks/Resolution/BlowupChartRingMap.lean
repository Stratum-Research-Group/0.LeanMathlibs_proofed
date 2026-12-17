import Foliation.AllRanks.Resolution.BlowupChartDatumIsDatum

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Foliation.AllRanks.Resolution

namespace BlowupChartRingMap

open Foliation.AllRanks.Resolution

section alg
variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

lemma algebraMap_mem_chartRing (b : ci.AdjoinRadical) : algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway b ∈ ci.chartRing := by
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← BlowupChartRing.ι_apply]; exact BlowupChartRing.ι_mem ci a
    | add p q hp hq => rw [RingHom.map_add, RingHom.map_add]; exact add_mem hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, _root_.map_mul, AdjoinRoot.mk_X, _root_.map_mul]
      exact mul_mem h ci.radical_mem_chartRing

end alg

variable {M M' : Type u} [CommRing M] [CommRing M'] {r r' : ℕ} (ci : BlowupChartData M r)
  (ciM : BlowupChartData M' r') (π : M →+* M') (hw : ciM.denominator = ci.denominator) (hN : ciM.exponent = ci.exponent)
  (hF : ciM.radicand = π ci.radicand)

include hw hN hF

lemma radicalPolynomial_map : ci.radicalPolynomial.map π = ciM.radicalPolynomial := by
  unfold BlowupChartData.radicalPolynomial
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hw, hN, hF]

lemma radicalPolynomial_eval₂_root : ci.radicalPolynomial.eval₂ ((AdjoinRoot.of ciM.radicalPolynomial).comp π) (AdjoinRoot.root ciM.radicalPolynomial) = 0 := by
  rw [← Polynomial.eval₂_map, Foliation.AllRanks.Resolution.BlowupChartRingMap.radicalPolynomial_map ci ciM π hw hN hF]
  exact AdjoinRoot.eval₂_root ciM.radicalPolynomial

def adjoinRadicalMap : ci.AdjoinRadical →+* ciM.AdjoinRadical :=
  AdjoinRoot.lift ((AdjoinRoot.of ciM.radicalPolynomial).comp π) (AdjoinRoot.root ciM.radicalPolynomial)
    (Foliation.AllRanks.Resolution.BlowupChartRingMap.radicalPolynomial_eval₂_root ci ciM π hw hN hF)

lemma adjoinRadicalMap_of (f : M) : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap ci ciM π hw hN hF (AdjoinRoot.of ci.radicalPolynomial f) = AdjoinRoot.of ciM.radicalPolynomial (π f) := by
  rw [Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap, AdjoinRoot.lift_of, RingHom.comp_apply]

lemma adjoinRadicalMap_root : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap ci ciM π hw hN hF (AdjoinRoot.root ci.radicalPolynomial) = AdjoinRoot.root ciM.radicalPolynomial := by
  rw [Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap, AdjoinRoot.lift_root]

lemma isUnit_adjoinRadicalMap_root : IsUnit (((algebraMap ciM.AdjoinRadical ciM.AdjoinRadicalAway).comp (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap ci ciM π hw hN hF))
    (AdjoinRoot.root ci.radicalPolynomial)) := by
  rw [RingHom.comp_apply, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap_root]
  exact BlowupChartRing.isUnit_radical ciM

def adjoinRadicalAwayMap : ci.AdjoinRadicalAway →+* ciM.AdjoinRadicalAway :=
  IsLocalization.Away.lift (AdjoinRoot.root ci.radicalPolynomial) (Foliation.AllRanks.Resolution.BlowupChartRingMap.isUnit_adjoinRadicalMap_root ci ciM π hw hN hF)

lemma adjoinRadicalAwayMap_algebraMap (a : ci.AdjoinRadical) : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway a) =
    algebraMap ciM.AdjoinRadical ciM.AdjoinRadicalAway (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap ci ciM π hw hN hF a) := by
  rw [Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap, IsLocalization.Away.lift_eq, RingHom.comp_apply]

lemma adjoinRadicalAwayMap_toAdjoinRadicalAway (f : M) : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f) := by
  rw [BlowupChartRing.ι_apply, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_algebraMap, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap_of, ← BlowupChartRing.ι_apply]

lemma adjoinRadicalAwayMap_radical : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF ci.radical = ciM.radical := by
  rw [BlowupChartData.radical, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_algebraMap, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap_root]; rfl

lemma adjoinRadicalAwayMap_radicalInv : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF ci.radicalInv = ciM.radicalInv := by
  have h := congrArg (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF) (BlowupChartRing.radicalInv_mul_radical ci)
  rw [_root_.map_mul, _root_.map_one, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical] at h
  calc Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF ci.radicalInv = Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF ci.radicalInv * (ciM.radical * ciM.radicalInv) := by
        rw [BlowupChartRing.radical_mul_radicalInv, mul_one]
    _ = (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF ci.radicalInv * ciM.radical) * ciM.radicalInv := by ring
    _ = ciM.radicalInv := by rw [h, one_mul]

lemma adjoinRadicalAwayMap_radicalZpow (n : ℤ) : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF (ci.radicalZpow n) = ciM.radicalZpow n := by
  unfold BlowupChartData.radicalZpow
  split_ifs
  · rw [_root_.map_pow, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical]
  · rw [_root_.map_pow, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radicalInv]

variable (hw1 : 1 ≤ ci.denominator) (hJ : ∀ e, ciM.reesIdeal e = (ci.reesIdeal e).map π)

include hw1 hJ in
lemma adjoinRadicalAwayMap_mem_chartRing : ∀ m ∈ ci.chartRing, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF m ∈ ciM.chartRing := by
  have hwM : 1 ≤ ciM.denominator := by rw [hw]; exact hw1
  intro m hm
  induction hm using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical]; exact ciM.radical_mem_chartRing
    · rw [_root_.map_mul, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radicalZpow]
      have hq1 : q.1 ∈ reesOfGens ci.reesGens ((q.2 : ℚ) / ci.denominator) :=
        fst_mem_rees_of_mem_gens ci.reesGens (p := (q.1, (q.2 : ℚ) / ci.denominator)) ⟨q.1, q.2, by simpa using hq, rfl⟩ le_rfl
      have hq2 : π q.1 ∈ ciM.reesIdeal ((((q.2 : ℤ)) : ℚ) / ciM.denominator) := by
        rw [hJ, hw, show (((q.2 : ℤ)) : ℚ) = (q.2 : ℚ) from Int.cast_natCast _]
        exact Ideal.mem_map_of_mem π hq1
      exact BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ciM hwM hq2
  | algebraMap f =>
    rw [show algebraMap M ci.AdjoinRadicalAway f = ci.toAdjoinRadicalAway f from rfl, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway]
    exact BlowupChartRing.ι_mem ciM (π f)
  | add x y _ _ hx hy => rw [_root_.map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [_root_.map_mul]; exact mul_mem hx hy

include hw1 hJ in
lemma exists_adjoinRadicalAwayMap_eq_of_mem_chartRing (hs : Function.Surjective π) :
    ∀ m' ∈ ciM.chartRing, ∃ m ∈ ci.chartRing, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF m = m' := by
  intro m' hm'
  induction hm' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨ci.radical, ci.radical_mem_chartRing, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical ci ciM π hw hN hF⟩
    · have hg : q.1 ∈ ciM.reesIdeal ((q.2 : ℚ) / ciM.denominator) :=
        fst_mem_rees_of_mem_gens ciM.reesGens (p := (q.1, (q.2 : ℚ) / ciM.denominator)) ⟨q.1, q.2, by simpa using hq, rfl⟩ le_rfl
      rw [hJ, Ideal.mem_map_iff_of_surjective π hs] at hg
      obtain ⟨g, hgJ, hgq⟩ := hg
      refine ⟨ci.toAdjoinRadicalAway g * ci.radicalZpow (-(q.2 : ℤ)), ?_, ?_⟩
      · rw [hw] at hgJ
        have hg2 : g ∈ ci.reesIdeal ((((q.2 : ℤ)) : ℚ) / ci.denominator) := by
          rw [show (((q.2 : ℤ)) : ℚ) = (q.2 : ℚ) from Int.cast_natCast _]; exact hgJ
        exact BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw1 hg2
      · rw [_root_.map_mul, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radicalZpow, hgq]
  | algebraMap f =>
    obtain ⟨g, rfl⟩ := hs f
    exact ⟨ci.toAdjoinRadicalAway g, BlowupChartRing.ι_mem ci g, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway ci ciM π hw hN hF g⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, _root_.map_add _ a b⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, mul_mem ha hb, _root_.map_mul _ a b⟩

lemma of_dvd_of_adjoinRadicalMap_eq_zero (hs : Function.Surjective π) (x : M) (hker : RingHom.ker π = Ideal.span {x})
    (c : ci.AdjoinRadical) (hc : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap ci ciM π hw hN hF c = 0) : ∃ b, c = AdjoinRoot.of ci.radicalPolynomial x * b := by
  induction c using AdjoinRoot.induction_on with
  | ih p =>
    rw [Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map] at hc
    have hc' : AdjoinRoot.mk ciM.radicalPolynomial (p.map π) = 0 := by
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]; exact hc
    rw [AdjoinRoot.mk_eq_zero] at hc'
    obtain ⟨q', hq'⟩ := hc'
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective π hs q'
    have hmem : p - ci.radicalPolynomial * q ∈ RingHom.ker (Polynomial.mapRingHom π) := by
      rw [RingHom.mem_ker, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_mul,
        Foliation.AllRanks.Resolution.BlowupChartRingMap.radicalPolynomial_map ci ciM π hw hN hF, hq', sub_self]
    rw [Polynomial.ker_mapRingHom, hker, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton'] at hmem
    obtain ⟨h, hh⟩ := hmem
    refine ⟨AdjoinRoot.mk ci.radicalPolynomial h, ?_⟩
    have e : p = ci.radicalPolynomial * q + Polynomial.C x * h := by rw [mul_comm (C x), hh]; ring
    rw [e, RingHom.map_add, _root_.map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, _root_.map_mul, AdjoinRoot.mk_C]

include hw1 in
lemma adjoinRadicalAwayMap_eq_zero_iff (hs : Function.Surjective π) (h0 : 0 < ci.numContacts) (hker : RingHom.ker π = Ideal.span {ci.contact ⟨0, h0⟩})
    (hwa : ci.scaledWeight ⟨0, h0⟩ = ci.denominator) :
    ∀ m ∈ ci.chartRing, (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF m = 0 ↔
      ∃ n : ℕ, ∃ y ∈ ci.chartRing, ci.radical ^ n * m = ci.chartContact ⟨0, h0⟩ * y) := by
  have hx'w : ci.chartContact ⟨0, h0⟩ * ci.radical ^ ci.denominator = ci.toAdjoinRadicalAway (ci.contact ⟨0, h0⟩) := by
    rw [BlowupChartData.chartContact, hwa, BlowupChartRing.radicalZpow_neg_natCast, mul_assoc, ← mul_pow, BlowupChartRing.radicalInv_mul_radical, one_pow, mul_one]
  have hπx : π (ci.contact ⟨0, h0⟩) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
  intro m _
  constructor
  · intro hm0
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial)) m
    obtain ⟨k, hk⟩ := t.2
    simp only at hat
    have h1 := congrArg (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF) hat
    rw [_root_.map_mul, hm0, zero_mul, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_algebraMap] at h1
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (AdjoinRoot.root ciM.radicalPolynomial)) ciM.AdjoinRadicalAway _).mp h1.symm
    simp only at hj
    have h2 : Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap ci ciM π hw hN hF (AdjoinRoot.root ci.radicalPolynomial ^ j * a) = 0 := by
      rw [_root_.map_mul, _root_.map_pow, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalMap_root]; exact hj
    obtain ⟨b, hb⟩ := Foliation.AllRanks.Resolution.BlowupChartRingMap.of_dvd_of_adjoinRadicalMap_eq_zero ci ciM π hw hN hF hs (ci.contact ⟨0, h0⟩) hker _ h2
    refine ⟨j + k, ci.radical ^ ci.denominator * algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway b,
      mul_mem (pow_mem ci.radical_mem_chartRing _) (Foliation.AllRanks.Resolution.BlowupChartRingMap.algebraMap_mem_chartRing ci b), ?_⟩
    have h3 := congrArg (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway) hb
    rw [_root_.map_mul, _root_.map_mul, _root_.map_pow, ← BlowupChartRing.ι_apply, ← hat, ← hk, _root_.map_pow] at h3
    rw [← mul_assoc, hx'w, ← h3, BlowupChartData.radical]
    ring
  · rintro ⟨n, y, _, hny⟩
    have h1 := congrArg (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF) hny
    rw [_root_.map_mul, _root_.map_mul, _root_.map_pow, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical, BlowupChartData.chartContact, _root_.map_mul, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway, hπx, _root_.map_zero, zero_mul,
      zero_mul] at h1
    exact ((BlowupChartRing.isUnit_radical ciM).pow n).mul_left_cancel (h1.trans (mul_zero _).symm)

end BlowupChartRingMap

theorem exists_chartRingMap_of_isRestrictionDatum : ∀ {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) {r : ℕ}
    (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ) (h0 : 0 < ci.numContacts),
    ci.ChartHypotheses Δ hr v → ci.contact ⟨0, h0⟩ ∈ Δ.ideal → ci.invariant ⟨0, h0⟩ = 1 →
    ∀ (Δ' : DerivationDatum M') (π : M →+* M') (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) {r' : ℕ} (hr' : Δ'.rank = r')
      (ciM : BlowupChartData M' r'),
      Δ'.IsLieDatum → IsRestrictionDatum Δ (ci.contact ⟨0, h0⟩) (fun j => ci.transversalField ⟨0, h0⟩ (Fin.cast hr j)) Δ' π ρ →
      ciM.ChartHypotheses Δ' hr' v.tail → ciM.denominator = ci.denominator → ciM.exponent = ci.exponent → ciM.radicand = π ci.radicand →
      (∀ e, ciM.reesIdeal e = (ci.reesIdeal e).map π) →
      ∃ τL : ci.AdjoinRadicalAway →+* ciM.AdjoinRadicalAway, (∀ f, τL (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f)) ∧ τL ci.radical = ciM.radical ∧
        (∀ m ∈ ci.chartRing, τL m ∈ ciM.chartRing) ∧ (∀ m' ∈ ciM.chartRing, ∃ m ∈ ci.chartRing, τL m = m') ∧
        (∀ m ∈ ci.chartRing, (τL m = 0 ↔ ∃ n : ℕ, ∃ y ∈ ci.chartRing, ci.radical ^ n * m = ci.chartContact ⟨0, h0⟩ * y)) := by
  intro M M' _ _ Δ r hr ci v h0 hH _ ha Δ' π ρ r' hr' ciM _ hRes _ hw hN hF hJ
  have hw1 : 1 ≤ ci.denominator := hH.2.1
  have hwa : ci.scaledWeight ⟨0, h0⟩ = ci.denominator := by
    obtain ⟨-, -, -, -, -, -, -, -, hwa, -⟩ := hH
    have := hwa ⟨0, h0⟩
    rw [ha, div_one] at this
    exact_mod_cast this
  obtain ⟨-, -, hs, hker, -⟩ := hRes
  exact ⟨Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway ci ciM π hw hN hF, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical ci ciM π hw hN hF,
    Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_mem_chartRing ci ciM π hw hN hF hw1 hJ, Foliation.AllRanks.Resolution.BlowupChartRingMap.exists_adjoinRadicalAwayMap_eq_of_mem_chartRing ci ciM π hw hN hF hw1 hJ hs,
    Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_eq_zero_iff ci ciM π hw hN hF hw1 hs h0 hker hwa⟩

end Foliation.AllRanks.Resolution

end
