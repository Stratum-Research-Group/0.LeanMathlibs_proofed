import Foliation.AllRanks.Resolution.ChartDatumIsDatum

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

def ChartInvLtWhereInvEq : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ),
    ci.ChartHypotheses Δ hr v → ∀ Dt : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt →
    ∀ D1 : DerivationDatum ci.chartRing, ci.IsChartDatum Δ hr Dt D1 →
      ∀ q1 : Ideal ci.chartRing, q1.IsPrime → D1.ideal ≤ q1 → Δ.invariantAt (q1.comap (algebraMap M ci.chartRing)) = v →
        InvariantLexLt (D1.invariantAt q1) v

theorem inv_eq_inv_comap_of_radical_notMem (h3 : AnyUniverse.InvariantBaseChange.{u}) {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r)
    (ci : BlowupChartData M r) (v : List ℚ) (hyp : ci.ChartHypotheses Δ hr v) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)
    (hext : ci.IsActionExtension Δ hr Dt) (D1 : DerivationDatum ci.chartRing) (hC : ci.IsChartDatum Δ hr Dt D1)
    (q1 : Ideal ci.chartRing) (hq1 : q1.IsPrime) (hR1 : D1.ideal ≤ q1) (hs : ci.radicalInChart ∉ q1) :
    D1.invariantAt q1 = Δ.invariantAt (q1.comap (algebraMap M ci.chartRing)) := by
  subst hr
  obtain ⟨h, hDD, hbr, hR⟩ := hC
  obtain ⟨hD, hw, hN, -, -, -, -, hdec, -, -, -, -, hRJ, -, -, -⟩ := hyp
  have hext' : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f) := fun i f => hext i f
  have hdisj : Disjoint (Submonoid.powers ci.radicalInChart : Set ci.chartRing) (q1 : Set ci.chartRing) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact hs (hq1.mem_of_pow_mem n hx)
  have hQ : (q1.map (algebraMap ci.chartRing ci.AdjoinRadicalAway)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers ci.radicalInChart) ci.AdjoinRadicalAway q1 hq1 hdisj
  have hQc : (q1.map (algebraMap ci.chartRing ci.AdjoinRadicalAway)).comap (algebraMap ci.chartRing ci.AdjoinRadicalAway) = q1 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers ci.radicalInChart) ci.AdjoinRadicalAway hq1 hdisj
  have hD1 := ChartDatum.isLieDatum_of_isChartDatum Dt D1 ⟨h, hDD, hbr, hR⟩ hD hw hN hext'
  have e1 := (h3 D1 (algebraMap ci.chartRing ci.AdjoinRadicalAway) (ChartDatum.chartBasisDer Dt D1 h) q1 (q1.map (algebraMap ci.chartRing ci.AdjoinRadicalAway))
    hD1 (ChartDatum.isLieDatum_chartDatumLocalized Dt D1 hD hw hN hext' h hbr) (ChartDatum.compat_chartBasisDer Dt D1 h hDD) hq1 hR1 hQ hQc).2.1
  have hRq : Δ.ideal ≤ q1.comap (algebraMap M ci.chartRing) := by
    intro f hf
    apply hR1
    rw [hR]
    exact ChartOverLowerInvariant.ideal_map_le_R1 ci Δ hw hRJ (Ideal.mem_map_of_mem _ hf)
  have hQc' : (q1.map (algebraMap ci.chartRing ci.AdjoinRadicalAway)).comap ci.toAdjoinRadicalAway = q1.comap (algebraMap M ci.chartRing) := by
    have e : ci.toAdjoinRadicalAway = (algebraMap ci.chartRing ci.AdjoinRadicalAway).comp (algebraMap M ci.chartRing) := RingHom.ext (fun _ => rfl)
    rw [e, ← Ideal.comap_comap, hQc]
  have e2 := (h3 Δ ci.toAdjoinRadicalAway Dt (q1.comap (algebraMap M ci.chartRing)) (q1.map (algebraMap ci.chartRing ci.AdjoinRadicalAway))
    hD (LocalizedChart.isLieDatum_localizedDatum Δ ci Dt hD hw hN hext') hext' (Ideal.comap_isPrime _ _) hRq hQ hQc').2.1
  have e3 := SameActions.inv_eq (ChartDatum.sameActions_chartDatumLocalized Dt D1 h hdec) (ChartDatum.chartDatumLocalized_R Dt D1 hw hRJ h hR)
    (q1.map (algebraMap ci.chartRing ci.AdjoinRadicalAway))
  rw [← e1, ← e2]
  exact e3

theorem invariantLexLt_inv_of_invariantLexLt_inv_comap (h3 : AnyUniverse.InvariantBaseChange.{u}) {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r)
    (ci : BlowupChartData M r) (v : List ℚ) (hyp : ci.ChartHypotheses Δ hr v) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)
    (hext : ci.IsActionExtension Δ hr Dt) (D1 : DerivationDatum ci.chartRing) (hC : ci.IsChartDatum Δ hr Dt D1)
    (q1 : Ideal ci.chartRing) (hq1 : q1.IsPrime) (hR1 : D1.ideal ≤ q1)
    (hlt : InvariantLexLt (Δ.invariantAt (q1.comap (algebraMap M ci.chartRing))) v) : InvariantLexLt (D1.invariantAt q1) v := by
  have hR1' : ci.chartIdeal Δ ≤ q1 := by
    obtain ⟨-, -, -, hR⟩ := hC
    rw [← hR]; exact hR1
  have hs : ci.radicalInChart ∉ q1 := (ChartOverLowerInvariant.chart_eq_base_near_of_invariantLexLt Δ hr ci v hyp q1 hq1 hR1' hlt).1 ci.radical_mem_chartRing
  rw [inv_eq_inv_comap_of_radical_notMem h3 Δ hr ci v hyp Dt hext D1 hC q1 hq1 hR1 hs]
  exact hlt

theorem invariantLexLt_inv_of_chartInvLtWhereInvEq (h3 : AnyUniverse.InvariantBaseChange.{u}) (hE : ChartInvLtWhereInvEq.{u}) : AnyUniverse.InvariantDropsOnBlowupChart.{u} := by
  intro M _ Δ r hr ci v hyp Dt hext D1 hC q1 hq1 hR1
  have hR1' : ci.chartIdeal Δ ≤ q1 := by
    obtain ⟨-, -, -, hR⟩ := hC
    rw [← hR]; exact hR1
  have hRq : Δ.ideal ≤ q1.comap (algebraMap M ci.chartRing) := by
    intro f hf
    exact hR1' (ChartOverLowerInvariant.ideal_map_le_R1 ci Δ hyp.2.1 hyp.2.2.2.2.2.2.2.2.2.2.2.2.1 (Ideal.mem_map_of_mem _ hf))
  rcases (hyp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (Ideal.comap_isPrime _ q1) hRq).1 with he | hlt
  · exact hE Δ hr ci v hyp Dt hext D1 hC q1 hq1 hR1 he
  · exact invariantLexLt_inv_of_invariantLexLt_inv_comap h3 Δ hr ci v hyp Dt hext D1 hC q1 hq1 hR1 hlt

end

end Foliation.AllRanks.Resolution

end
