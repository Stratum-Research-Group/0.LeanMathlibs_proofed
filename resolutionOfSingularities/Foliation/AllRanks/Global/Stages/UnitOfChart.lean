import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse
import Foliation.AllRanks.Global.Stages.ChartRingPointExists

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution AnyUniverse

universe u

theorem actionLocal_mul {M : Type*} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)
    (η : Fin r → ci.AdjoinRadicalAway) (a b : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt η (a * b) = a * ci.actionLocal Dt η b + b * ci.actionLocal Dt η a := by
  unfold BlowupChartData.actionLocal
  simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem actionLocal_pow {M : Type*} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)
    (η : Fin r → ci.AdjoinRadicalAway) (a : ci.AdjoinRadicalAway) (n : ℕ) :
    ci.actionLocal Dt η (a ^ n) = (n : ci.AdjoinRadicalAway) * a ^ (n - 1) * ci.actionLocal Dt η a := by
  unfold BlowupChartData.actionLocal
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wa_zero_eq_w {M : Type*} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r)
    (v : List ℚ) (hci : ci.ChartHypotheses Δ hr v) (h0 : 0 < ci.numContacts) (ha : ci.invariant ⟨0, h0⟩ = 1) :
    ci.scaledWeight ⟨0, h0⟩ = ci.denominator := by
  have := hci.2.2.2.2.2.2.2.2.1 ⟨0, h0⟩
  rw [ha, div_one] at this
  exact_mod_cast this

theorem xt_mem_R1 {M : Type*} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r)
    (v : List ℚ) (hci : ci.ChartHypotheses Δ hr v) (h0 : 0 < ci.numContacts) (ha : ci.invariant ⟨0, h0⟩ = 1)
    (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) (hxR : ci.contact ⟨0, h0⟩ ∈ Δ.ideal) :
    (⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) ∈ ci.chartIdeal Δ := by
  apply Ideal.subset_span
  refine ⟨ci.contact ⟨0, h0⟩, hxR, ?_⟩
  show ci.toAdjoinRadicalAway (ci.contact ⟨0, h0⟩) * ci.radicalZpow (-(ci.scaledWeight ⟨0, h0⟩ : ℤ)) = _
  rw [wa_zero_eq_w Δ hr ci v hci h0 ha]

theorem exists_unit_derivation_first_contact {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r)
    (v : List ℚ) (hci : ci.ChartHypotheses Δ hr v) (h0 : 0 < ci.numContacts) (ha : ci.invariant ⟨0, h0⟩ = 1)
    (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (hDt : ci.IsActionExtension Δ hr Dt) (D1 : DerivationDatum ci.chartRing)
    (hD1 : ci.IsChartDatum Δ hr Dt D1) (h : D1.rank = ci.numContacts + ci.complementRank) (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) :
    ∃ m : ci.chartRing, D1.derivation (Fin.cast h.symm ⟨0, by omega⟩) ⟨ci.chartContact ⟨0, h0⟩, hx⟩ =
      1 - (ci.denominator : ci.chartRing) * m * ⟨ci.chartContact ⟨0, h0⟩, hx⟩ := by
  have hwa0 := wa_zero_eq_w Δ hr ci v hci h0 ha
  have hw : 1 ≤ ci.denominator := hci.2.1
  have hYx := hci.2.2.2.2.2.1
  have h0' : 0 < ci.numContacts + ci.complementRank := by omega
  obtain ⟨m, hmM, hm⟩ := (AnyUniverse.blowupChartIsDatum Δ hr ci v hci Dt hDt).2.1 (ci.chartBasis ⟨0, h0'⟩)
    (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨h', hact, -, -⟩ := hD1
  refine ⟨⟨m, hmM⟩, ?_⟩
  apply Subtype.ext
  set s := ci.radical with hs
  set η := ci.chartBasis ⟨0, h0'⟩ with hη
  have he : ((D1.derivation (Fin.cast h.symm ⟨0, h0'⟩) ⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) : ci.AdjoinRadicalAway) =
      ci.actionLocal Dt η (ci.chartContact ⟨0, h0⟩) := by
    rw [hact]; rfl
  have hb1 : η = fun i => s ^ ci.denominator * ci.toAdjoinRadicalAway (ci.transversalField ⟨0, h0⟩ i) := by
    rw [hη]
    unfold BlowupChartData.chartBasis
    rw [show (⟨0, h0'⟩ : Fin (ci.numContacts + ci.complementRank)) = Fin.castAdd ci.complementRank ⟨0, h0⟩ from rfl, Fin.addCases_left, hwa0]
  have hxs : ci.chartContact ⟨0, h0⟩ * s ^ ci.denominator = ci.toAdjoinRadicalAway (ci.contact ⟨0, h0⟩) := by
    unfold BlowupChartData.chartContact
    rw [hwa0, mul_assoc, hs, radicalZpow_neg_mul_radical_pow', mul_one]
  have hactι : ci.actionLocal Dt η (ci.toAdjoinRadicalAway (ci.contact ⟨0, h0⟩)) = s ^ ci.denominator := by
    rw [hb1]
    unfold BlowupChartData.actionLocal
    rw [← Equiv.sum_comp (finCongr hr)]
    have hDt' : ∀ i f, Dt (Fin.cast hr i) (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f) := hDt
    simp only [finCongr_apply, hDt', mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum]
    have := hYx ⟨0, h0⟩ ⟨0, h0⟩
    simp only [if_true] at this
    unfold DerivationDatum.action at this
    rw [this, map_one, mul_one]
  have hacts : ci.actionLocal Dt η (s ^ ci.denominator) = (ci.denominator : ci.AdjoinRadicalAway) * s ^ ci.denominator * m := by
    rw [actionLocal_pow, hm]
    obtain ⟨w', hw'⟩ : ∃ w', ci.denominator = w' + 1 := ⟨ci.denominator - 1, by omega⟩
    rw [hw', Nat.add_sub_cancel, pow_succ]
    ring
  have hkey := actionLocal_mul ci Dt η (ci.chartContact ⟨0, h0⟩) (s ^ ci.denominator)
  rw [hxs, hactι, hacts] at hkey
  have hu : IsUnit (s ^ ci.denominator) := (BlowupChartGenerators.radical_isUnit ci).pow _
  have hfin : ci.actionLocal Dt η (ci.chartContact ⟨0, h0⟩) = 1 - (ci.denominator : ci.AdjoinRadicalAway) * m * ci.chartContact ⟨0, h0⟩ := by
    apply hu.mul_left_cancel
    linear_combination -hkey
  rw [he, hfin]
  simp
