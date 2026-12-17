import Foliation.AllRanks.Global.Stages.ReesIdealBaseChange
import Foliation.AllRanks.Resolution.ChartBaseChangeDatum

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

abbrev transportedChartData {M L : Type u} [CommRing M] [CommRing L] {r : ℕ} (ci : BlowupChartData M r) (lam : M →+* L)
    (x'' : Fin ci.numContacts → L) (Y'' : Fin ci.numContacts → Fin r → L) (β'' : Fin ci.complementRank → Fin r → L) (SJ'' : List (L × ℕ)) :
    BlowupChartData L r :=
  ⟨ci.numContacts, ci.complementRank, ci.invariant, x'', Y'', β'', ci.denominator, ci.exponent, ci.scaledWeight, SJ'', lam ci.radicand⟩

section chOf

variable {M L : Type u} [CommRing M] [CommRing L] {r : ℕ} (ci : BlowupChartData M r) (lam : M →+* L)
    (x'' : Fin ci.numContacts → L) (Y'' : Fin ci.numContacts → Fin r → L) (β'' : Fin ci.complementRank → Fin r → L) (SJ'' : List (L × ℕ))

def transportedAdjoinRadicalMap : ci.AdjoinRadicalAway →+* (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway := ChartBaseChange.localizedChartMap lam ci

theorem transportedAdjoinRadicalMap_algebraMap (f : M) : transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (ci.toAdjoinRadicalAway f) = (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (lam f) :=
  ChartBaseChange.localizedChartMap_ι lam ci f

theorem transportedAdjoinRadicalMap_radical : transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' ci.radical = (transportedChartData ci lam x'' Y'' β'' SJ'').radical :=
  ChartBaseChange.localizedChartMap_radical lam ci

theorem transportedAdjoinRadicalMap_radicalInv : transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' ci.radicalInv = (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv :=
  ChartBaseChange.localizedChartMap_radicalInv lam ci

theorem generator_mem_reesIdeal {A : Type u} [CommRing A] {r' : ℕ} (c : BlowupChartData A r') (q : A × ℕ) (hq : q ∈ c.idealGens) :
    q.1 ∈ c.reesIdeal ((q.2 : ℚ) / c.denominator) := by
  apply Ideal.subset_span
  refine ⟨[(q.1, (q.2 : ℚ) / c.denominator)], ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨q.1, q.2, hq, rfl⟩
  · simp
  · simp

theorem transportedAdjoinRadicalMap_mem_chartRing (hw : 1 ≤ ci.denominator) (hJ : ∀ e, (ci.reesIdeal e).map lam ≤ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal e) :
    ∀ m ∈ ci.chartRing, transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' m ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing := by
  intro m hm
  induction hm using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [transportedAdjoinRadicalMap_radical]
      exact BlowupChartData.radical_mem_chartRing _
    · rw [BlowupChartGenerators.radicalZpow_neg_natCast, _root_.map_mul, _root_.map_pow, transportedAdjoinRadicalMap_algebraMap, transportedAdjoinRadicalMap_radicalInv]
      exact BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr (transportedChartData ci lam x'' Y'' β'' SJ'') hw q.2 (lam q.1)
        (hJ _ (Ideal.mem_map_of_mem lam (generator_mem_reesIdeal ci q hq)))
  | algebraMap a =>
    have e : transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (algebraMap M ci.AdjoinRadicalAway a) = (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (lam a) :=
      transportedAdjoinRadicalMap_algebraMap ci lam x'' Y'' β'' SJ'' a
    rw [e]
    exact Subalgebra.algebraMap_mem _ (lam a)
  | add x y _ _ hx hy =>
    rw [_root_.map_add]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [_root_.map_mul]
    exact Subalgebra.mul_mem _ hx hy

def transportedChartRingMap (hw : 1 ≤ ci.denominator) (hJ : ∀ e, (ci.reesIdeal e).map lam ≤ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal e) :
    ci.chartRing →+* (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing :=
  ((transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'').comp ci.chartRing.val.toRingHom).codRestrict (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing
    (fun m => transportedAdjoinRadicalMap_mem_chartRing ci lam x'' Y'' β'' SJ'' hw hJ m m.2)

theorem transportedChartRingMap_coe (hw : 1 ≤ ci.denominator) (hJ : ∀ e, (ci.reesIdeal e).map lam ≤ (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal e)
    (m : ci.chartRing) : ((transportedChartRingMap ci lam x'' Y'' β'' SJ'' hw hJ m : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing) :
      (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway) = transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' m := rfl

theorem exists_transportedChartRing_map_extending {T1 : Type u} [CommRing T1] [IsDomain T1] (Δ : DerivationDatum M) (ΔL : DerivationDatum L) (hr : Δ.rank = r)
    (hrL : ΔL.rank = r) (vc : List ℚ) (hci : ci.ChartHypotheses Δ hr vc) (hch : (transportedChartData ci lam x'' Y'' β'' SJ'').ChartHypotheses ΔL hrL vc)
    (hJ : ∀ e, (ci.reesIdeal e).map lam = (transportedChartData ci lam x'' Y'' β'' SJ'').reesIdeal e)
    (p1 : ci.chartRing →+* T1) (πL : L →+* T1) (hπ : ∀ f, πL (lam f) = p1 (algebraMap M ci.chartRing f))
    (hs0 : p1 ci.radicalInChart ≠ 0) :
    ∃ ph : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing →+* T1,
      (∀ m, ph (transportedChartRingMap ci lam x'' Y'' β'' SJ'' hci.2.1 (fun e => (hJ e).le) m) = p1 m) ∧
      (∀ f, ph (algebraMap L _ f) = πL f) ∧ ph (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInChart = p1 ci.radicalInChart := by
  classical
  have hw : 1 ≤ ci.denominator := hci.2.1
  let j : T1 →+* FractionRing T1 := algebraMap T1 (FractionRing T1)
  have hj : Function.Injective j := IsFractionRing.injective T1 (FractionRing T1)
  have hsF : ci.radicalInChart ^ (ci.denominator * ci.exponent) = algebraMap M ci.chartRing ci.radicand := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    exact BlowupChartGenerators.radical_pow ci
  have hev : (transportedChartData ci lam x'' Y'' β'' SJ'').radicalPolynomial.eval₂ (j.comp πL) (j (p1 ci.radicalInChart)) = 0 := by
    rw [BlowupChartGenerators.eval₂_poly]
    show j (p1 ci.radicalInChart) ^ (ci.denominator * ci.exponent) - j (πL (lam ci.radicand)) = 0
    rw [← _root_.map_pow, ← _root_.map_pow, hsF, hπ, sub_self]
  have hs0' : j (p1 ci.radicalInChart) ≠ 0 := fun h0 => hs0 (hj (by rw [h0, _root_.map_zero]))
  have hψu : IsUnit ((AdjoinRoot.lift (j.comp πL) (j (p1 ci.radicalInChart)) hev)
      (AdjoinRoot.root (transportedChartData ci lam x'' Y'' β'' SJ'').radicalPolynomial)) := by
    rw [AdjoinRoot.lift_root]
    exact Ne.isUnit hs0'
  let Ph : (transportedChartData ci lam x'' Y'' β'' SJ'').AdjoinRadicalAway →+* FractionRing T1 :=
    IsLocalization.Away.lift (AdjoinRoot.root (transportedChartData ci lam x'' Y'' β'' SJ'').radicalPolynomial) hψu
  have hPhι : ∀ f, Ph ((transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway f) = j (πL f) := by
    intro f
    show IsLocalization.Away.lift _ hψu ((transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway f) = _
    rw [BlowupChartGenerators.ι_eq_algebraMap, IsLocalization.Away.lift_eq]
    exact AdjoinRoot.lift_of hev
  have hPhs : Ph (transportedChartData ci lam x'' Y'' β'' SJ'').radical = j (p1 ci.radicalInChart) := by
    show IsLocalization.Away.lift _ hψu (algebraMap _ _ (AdjoinRoot.root _)) = _
    rw [IsLocalization.Away.lift_eq]
    exact AdjoinRoot.lift_root hev

  have ha : (Ph.comp (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'')).comp ci.chartRing.val.toRingHom = j.comp p1 := by
    apply chartRing_ringHom_ext_of_domain ci
    · intro f
      show Ph (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (ci.toAdjoinRadicalAway f)) = j (p1 (algebraMap M ci.chartRing f))
      rw [transportedAdjoinRadicalMap_algebraMap, hPhι, hπ]
    · show Ph (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' ci.radical) = j (p1 ci.radicalInChart)
      rw [transportedAdjoinRadicalMap_radical, hPhs]
    · show Ph (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' ci.radical) ≠ 0
      rw [transportedAdjoinRadicalMap_radical, hPhs]
      exact hs0'
  have ha' : ∀ m : ci.chartRing, Ph (transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' m) = j (p1 m) := fun m =>
    congrArg (fun φ : ci.chartRing →+* FractionRing T1 => φ m) ha

  have key : ∀ (k : ℕ) (f : L), f ∈ (ci.reesIdeal ((k : ℚ) / ci.denominator)).map lam →
      Ph ((transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway f * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ k) ∈ j.range := by
    intro k f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f0, hf0, rfl⟩ := hx
      have hm0 : ci.toAdjoinRadicalAway f0 * ci.radicalInv ^ k ∈ ci.chartRing := BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr ci hw k f0 hf0
      have e : (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (lam f0) * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ k =
          transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' ((⟨_, hm0⟩ : ci.chartRing) : ci.AdjoinRadicalAway) := by
        show _ = transportedAdjoinRadicalMap ci lam x'' Y'' β'' SJ'' (ci.toAdjoinRadicalAway f0 * ci.radicalInv ^ k)
        rw [_root_.map_mul, _root_.map_pow, transportedAdjoinRadicalMap_algebraMap, transportedAdjoinRadicalMap_radicalInv]
      rw [e, ha']
      exact ⟨_, rfl⟩
    | zero =>
      rw [_root_.map_zero, zero_mul, _root_.map_zero]
      exact Subring.zero_mem _
    | add x y _ _ hx hy =>
      rw [_root_.map_add, add_mul, _root_.map_add]
      exact Subring.add_mem _ hx hy
    | smul c x _ hx =>
      have e : (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway (c * x) * (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ k =
          (transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway c * ((transportedChartData ci lam x'' Y'' β'' SJ'').toAdjoinRadicalAway x *
            (transportedChartData ci lam x'' Y'' β'' SJ'').radicalInv ^ k) := by
        rw [_root_.map_mul, mul_assoc]
      rw [smul_eq_mul, e, _root_.map_mul]
      exact Subring.mul_mem _ ⟨πL c, (hPhι c).symm⟩ hx
  have hB1 := (AnyUniverse.blowupChartIndependentOfChoices ΔL hrL (transportedChartData ci lam x'' Y'' β'' SJ'') vc hch).1
  have hb : ∀ m ∈ (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing, Ph m ∈ j.range := by
    intro m hm
    rw [hB1] at hm
    induction hm using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨n, f, hf, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [hPhs]
        exact ⟨_, rfl⟩
      · rcases le_or_gt n 0 with hn | hn
        · have e : (transportedChartData ci lam x'' Y'' β'' SJ'').radicalZpow (-n) = (transportedChartData ci lam x'' Y'' β'' SJ'').radical ^ (-n).toNat := by
            unfold BlowupChartData.radicalZpow
            rw [if_pos (by omega)]
          rw [e, _root_.map_mul, _root_.map_pow, hPhι, hPhs, ← _root_.map_pow, ← _root_.map_mul]
          exact ⟨_, rfl⟩
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
          rw [BlowupChartGenerators.radicalZpow_neg_natCast]
          rw [← hJ] at hf
          have hf' : f ∈ (ci.reesIdeal ((k : ℚ) / ci.denominator)).map lam := by
            have e2 : (((k : ℤ) : ℚ) / ((transportedChartData ci lam x'' Y'' β'' SJ'').denominator : ℚ)) = (k : ℚ) / ci.denominator := by
              push_cast
              rfl
            rw [e2] at hf
            exact hf
          exact key k f hf'
    | algebraMap a =>
      exact ⟨πL a, (hPhι a).symm⟩
    | add x y _ _ hx hy =>
      rw [_root_.map_add]
      exact Subring.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      rw [_root_.map_mul]
      exact Subring.mul_mem _ hx hy

  let ph0 : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing →+* j.range :=
    (Ph.comp (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing.val.toRingHom).codRestrict j.range (fun m => hb m m.2)
  let e : T1 ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  have he : ∀ (t : T1) (x : (transportedChartData ci lam x'' Y'' β'' SJ'').chartRing), Ph x = j t → e.symm (ph0 x) = t := by
    intro t x hx
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext hx
  refine ⟨(e.symm : j.range →+* T1).comp ph0, fun m => ?_, fun f => ?_, ?_⟩
  · exact he _ _ (ha' m)
  · exact he _ _ (hPhι f)
  · exact he _ _ hPhs

end chOf

end Foliation.AllRanks.Global.Stages

end
