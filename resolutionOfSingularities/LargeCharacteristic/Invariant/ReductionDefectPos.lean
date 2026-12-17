import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.LimitLemma.GaussValueFacts
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Foundations.CentreIdeals

noncomputable section

namespace LargeCharacteristic

open LimitLemma

theorem reductionDefectPos_psi_mono {N : ℕ} (g : Gauge N) {σ : Type*} [Fintype σ]
    (hσ : Fintype.card σ ≤ N) {w w' : σ → ℝ} (h : ∀ s, w s ≤ w' s) : g.psi w ≤ g.psi w' :=
  (g.psi_strictMono hσ).monotone h

theorem reductionDefectPos_psi_add_le {N : ℕ} [NeZero N] (g : Gauge N) {p : ℕ}
    (hG : ConditionG N g.c p) {σ : Type*} [Fintype σ] (hσ : Fintype.card σ ≤ N) (w : σ → ℝ)
    {Z : ℝ} (hZ : 0 ≤ Z) : g.psi (fun s => w s + Z) ≤ g.psi w + 2 * g.first * Z := by
  classical
  have hsum : ∑ j, g.c j ≤ 2 * g.first := by
    have h0 := g.sum_lt_of_conditionG p hG 0
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => (0 : Fin N) < j) g.c
    have hnot : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ (0 : Fin N) < j), g.c j = g.c 0 := by
      rw [Finset.sum_eq_single (0 : Fin N)]
      · intro j hj hj0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact absurd (le_antisymm hj (Fin.zero_le j)) hj0
      · intro h
        simp at h
    unfold Gauge.first
    linarith
  have : Nonempty (σ ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using hσ)
  refine ciSup_le fun ι => ?_
  have h1 : ∑ s, g.c (ι s) * (w s + Z) = ∑ s, g.c (ι s) * w s + Z * ∑ s, g.c (ι s) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∑ s, g.c (ι s) ≤ ∑ j, g.c j := by
    rw [← Finset.sum_map Finset.univ ι g.c]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => (g.pos j).le
  rw [h1]
  have h3 := g.sum_le_psi w ι
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans hsum) hZ]

variable {p m N : ℕ} [Fact p.Prime] {ι : Type*}

theorem reductionDefectPos_inv_le [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hmN : m + 1 ≤ N) (S : Setting p (m + 1)) (F : MonicSystem S.Lam ι)
    (V : Centre (Fin (m + 1)) S.k)
    (hpsi : g.psi V.w ≤ g.psi S.centre.w - gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * S.defect V.Y)
    (hΔpos : 0 < S.defect V.Y)
    (hclose : ∀ (i : ι) (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser)),
      (∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
        centreValuation (MonicSystem.reductionShift V Z hZ) a) →
      ∀ s : ℝ, s < 1 + Z - 4 * S.defect V.Y / p →
        ∃ a : S.Ser, MvPowerSeries.constantCoeff a = 0 ∧
          ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
            (s : WithTop ℝ) < ν (θ - algebraMap S.Ser (RootClosure S.Ser) a))
    (hdom : ∀ (i : ι) (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser)),
      (∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
        centreValuation (MonicSystem.reductionShift V Z hZ) a) →
      ∀ (a : S.Ser), MvPowerSeries.constantCoeff a = 0 →
        (∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
          (1 : WithTop ℝ) < ν (θ - algebraMap S.Ser (RootClosure S.Ser) a)) →
        ∃ V'' : Centre (Fin (m + 1)) S.k, V''.Y = V.Y ∧ V''.w = (fun s => min (V.w s + Z) 1) ∧
          ∀ l : ℕ, 1 ≤ l → l ≤ F.deg →
            (Polynomial.taylor a ((F.f i).map S.red)).coeff (F.deg - l) ∈ V''.ideal l) :
    (F.map S.red).inv g ≤
      ENNReal.ofReal (g.psi S.centre.w - gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ *
        S.defect V.Y / 2) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set Δ := S.defect V.Y
  set Z : ℝ := 5 * Δ / p
  have hZ : 0 ≤ Z := by positivity
  obtain ⟨ν, hν⟩ := rootGaussValue_exists_extension (centreValuation (MonicSystem.reductionShift V Z hZ))
    (fun a ha => by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1
        (Centre.value_ne_top (MonicSystem.reductionShift V Z hZ) ha)
      rw [centreValuation_apply, ← hr]
      exact WithTop.coe_ne_top)
  have hs : (1 : ℝ) < 1 + Z - 4 * Δ / p := by
    have : 1 + Z - 4 * Δ / p = 1 + Δ / p := by simp only [Z]; ring
    rw [this]
    have : 0 < Δ / p := div_pos hΔpos hp0
    linarith
  choose a ha0 ha using fun i => hclose i Z hZ ν hν 1 hs
  choose V'' hY hw hmem using fun i => hdom i Z hZ ν hν (a i) (ha0 i) (by simpa using ha i)
  let Vs : Centre (Fin (m + 1)) S.k :=
    ⟨V.Y, fun s => min (V.w s + Z) 1, V.isParameters,
      fun s => le_min (add_nonneg (V.nonneg s) hZ) zero_le_one⟩
  have hideal : ∀ i (l : ℝ), (V'' i).ideal l = Vs.ideal l := by
    intro i l
    simp only [Centre.ideal, hY i, hw i, Vs]
  have hadm : (F.map S.red).Admissible a Vs :=
    ⟨fun s => min_le_right _ _, fun i l h1 h2 => by
      rw [← hideal i l]
      exact hmem i l h1 h2⟩
  have hcard : Fintype.card (Fin (m + 1)) ≤ N := by simpa using hmN
  refine ((F.map S.red).inv_le g hadm).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : g.psi Vs.w ≤ g.psi (fun s => V.w s + Z) :=
    reductionDefectPos_psi_mono g hcard fun s => min_le_left _ _
  have h2 := reductionDefectPos_psi_add_le g hg.1 hcard V.w hZ

  have hκ : gaugeKappa N ≤ gaugeKappa (m + 1) := by
    unfold gaugeKappa
    have : (1 / 6 : ℝ) ^ (N - 1) ≤ (1 / 6 : ℝ) ^ (m + 1 - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hc : g.last ≤ g.c ⟨m, by omega⟩ :=
    g.strictAnti.antitone (show (⟨m, by omega⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ from
      Fin.mk_le_mk.2 (by omega))
  have hκpos : 0 < gaugeKappa N := gaugeKappa_pos N
  have hlast : 0 < g.last := g.pos _
  have hfirst : 0 < g.first := g.pos _
  have hprod : gaugeKappa N * g.last ≤ gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ :=
    mul_le_mul hκ hc hlast.le (gaugeKappa_pos _).le
  have hgood : 20 * g.first ≤ p * (gaugeKappa N * g.last) := by
    have := hg.2
    rw [div_le_iff₀ (mul_pos hκpos hlast)] at this
    linarith
  have key : 2 * g.first * Z ≤ gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * Δ / 2 := by
    simp only [Z]
    rw [show 2 * g.first * (5 * Δ / p) = 10 * g.first * Δ / p by ring, div_le_iff₀ hp0]
    nlinarith [mul_le_mul_of_nonneg_left hprod (le_of_lt hp0), hΔpos]
  linarith

end LargeCharacteristic

end
