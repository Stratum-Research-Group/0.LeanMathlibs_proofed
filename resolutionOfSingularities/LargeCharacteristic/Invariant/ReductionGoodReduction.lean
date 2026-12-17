import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionSteps
import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.LimitLemma.GaussValueFacts

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma
open scoped ENNReal

universe u

variable {p m N : ℕ} [Fact p.Prime] {ι : Type*}

theorem reductionGoodReduction_psi_mono {N : ℕ} (g : Gauge N) {σ : Type*} [Fintype σ] {w w' : σ → ℝ}
    (h : ∀ s, w s ≤ w' s) : g.psi w ≤ g.psi w' := by
  unfold Gauge.psi
  exact ciSup_mono (Set.finite_range _).bddAbove fun ι =>
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (g.pos _).le

theorem reductionGoodReduction_filled_pos {n : ℕ} (S : Setting.{u} p n) {d : ℝ} (hd : 0 < d) (s : Fin n) :
    0 < (S.filled d).centre.w s := by
  show 0 < S.filledWeights d s
  unfold Setting.filledWeights
  split_ifs with h
  · exact lt_max_of_lt_left hd
  · exact lt_of_le_of_ne (S.centre.nonneg s) (Ne.symm h)

theorem reductionGoodReduction_filled_le_one {n : ℕ} (S : Setting.{u} p n) (hw1 : ∀ s, S.centre.w s ≤ 1)
    {d : ℝ} (hd : d ≤ 1) (s : Fin n) : (S.filled d).centre.w s ≤ 1 := by
  show S.filledWeights d s ≤ 1
  unfold Setting.filledWeights
  split_ifs with h
  · exact max_le hd zero_le_one
  · exact hw1 s

theorem reductionGoodReduction_le_filled {n : ℕ} (S : Setting.{u} p n) (d : ℝ) (s : Fin n) :
    S.centre.w s ≤ (S.filled d).centre.w s := by
  show S.centre.w s ≤ S.filledWeights d s
  unfold Setting.filledWeights
  split_ifs with h
  · rw [h]; exact le_max_right _ _
  · exact le_rfl

theorem reductionGoodReduction_tendsto_filled {n : ℕ} (S : Setting.{u} p n) (d : ℕ → ℝ)
    (hd0 : Filter.Tendsto d Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j => S.filledWeights (d j)) Filter.atTop (nhds S.centre.w) := by
  rw [tendsto_pi_nhds]
  intro s
  unfold Setting.filledWeights
  by_cases h : S.centre.w s = 0
  · simp only [h, if_true]
    have := ((continuous_id.max (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))).tendsto (0 : ℝ)).comp hd0
    simpa [Function.comp_def] using this
  · simp only [h, if_false]
    exact tendsto_const_nhds

theorem reductionGoodReduction_filled_io {n : ℕ} (S : Setting.{u} p n) (d : ℝ) : (S.filled d).io = S.io := by
  have h := S.io_isExpansion
  exact (S.filled d).isExpansion_eq (S.filled d).io_isExpansion
    ⟨h.apply_C, h.apply_X, h.isIntegral_coeff⟩

theorem reductionGoodReduction_admissible_filled (S : Setting.{u} p (m + 1)) (F : MonicSystem S.Lam ι)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) {d : ℝ} (hd : d ≤ 1) :
    (F.map (S.filled d).io).Admissible c (S.filled d).centre := by
  rw [reductionGoodReduction_filled_io]
  exact admissible_of_weight_le (F.map S.io) (v' := (S.filled d).centre) hadm rfl (reductionGoodReduction_le_filled S d)
    (reductionGoodReduction_filled_le_one S hadm.1 hd)

theorem reductionGoodReduction_capped [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p) (hmN : m + 1 ≤ N)
    (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre)
    (hnot : ¬ (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)) {d : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) :
    ∃ V : Centre (Fin (m + 1)) S.k, (S.filled d).Dominates V ∧ (∀ s, 0 < V.w s ∧ V.w s ≤ 1) ∧
      0 ≤ (S.filled d).defect V.Y ∧
      (∀ s, ((S.filled d).ubar (V.Y s)).toReal ≤ V.w s ∧
        V.w s ≤ ((S.filled d).ubar (V.Y s)).toReal + 2 * (S.filled d).defect V.Y) ∧
      g.psi V.w ≤ g.psi (S.filled d).centre.w -
        gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * (S.filled d).defect V.Y ∧
      (S.filled d).defect V.Y ≤
        2 * (g.psi (S.filledWeights d) - g.psi S.centre.w) /
          (gaugeKappa (m + 1) * g.c ⟨m, by omega⟩) := by
  have hw := reductionGoodReduction_filled_pos S hd
  have hw1 := reductionGoodReduction_filled_le_one S hadm.1 hd1
  obtain ⟨V, hV, hVw, hΔ, hbe, hpsi⟩ :=
    reduction_exists_capped_centre g hg hmN (S.filled d) hw hw1
  refine ⟨V, hV, hVw, hΔ, hbe, hpsi, ?_⟩
  have hKpos : 0 < gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ := mul_pos (gaugeKappa_pos _) (g.pos _)
  have hpsiV : 0 ≤ g.psi V.w := g.psi_nonneg fun s => (hVw s).1.le
  have hpsiw : g.psi (S.filled d).centre.w = g.psi (S.filledWeights d) := rfl
  have hmono : g.psi S.centre.w ≤ g.psi (S.filledWeights d) :=
    reductionGoodReduction_psi_mono g (reductionGoodReduction_le_filled S d)
  rw [le_div_iff₀ hKpos]
  rcases hΔ.eq_or_lt with h0 | hpos
  · rw [← h0]
    nlinarith
  · have hinv := reduction_inv_le_of_defect_pos g hg hmN (S.filled d) hw F hW c
      (reductionGoodReduction_admissible_filled S F c hadm hd1) V hV hVw hΔ hbe hpsi hpos
    have h1 : ENNReal.ofReal (g.psi S.centre.w) ≤
        ENNReal.ofReal (g.psi (S.filledWeights d) -
          gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * (S.filled d).defect V.Y / 2) :=
      (not_lt.1 hnot).trans hinv
    rw [hpsiw] at hpsi
    have hnn : 0 ≤ g.psi (S.filledWeights d) -
        gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * (S.filled d).defect V.Y / 2 := by
      nlinarith
    have h2 := (ENNReal.ofReal_le_ofReal_iff hnn).1 h1
    nlinarith

theorem reductionGoodReduction_tendsto_defect [NeZero N] (g : Gauge N) {n : ℕ} (S : Setting.{u} p n)
    (d : ℕ → ℝ) (hd0 : Filter.Tendsto d Filter.atTop (nhds 0)) (K : ℝ) (Δ : ℕ → ℝ)
    (hΔ0 : ∀ j, 0 ≤ Δ j)
    (hΔ : ∀ j, Δ j ≤ 2 * (g.psi (S.filledWeights (d j)) - g.psi S.centre.w) / K) :
    Filter.Tendsto Δ Filter.atTop (nhds 0) := by
  have h1 := (g.psi_continuous.tendsto S.centre.w).comp (reductionGoodReduction_tendsto_filled S d hd0)
  have h2 : Filter.Tendsto (fun j => 2 * (g.psi (S.filledWeights (d j)) - g.psi S.centre.w) / K)
      Filter.atTop (nhds 0) := by
    have := ((h1.sub_const (g.psi S.centre.w)).const_mul 2).div_const K
    simpa [Function.comp_def] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hΔ0 hΔ

theorem reductionGoodReduction_seq_pos (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 := by
  have h : (1 : ℝ) ≤ (j : ℝ) + 1 := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h⟩

theorem reductionGoodReduction_hasGoodReduction [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hmN : m + 1 ≤ N) (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre)
    (hnot : ¬ (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)) : S.HasGoodReduction := by
  have hcap := fun j : ℕ => reductionGoodReduction_capped g hg hmN S F hW c hadm hnot
    (reductionGoodReduction_seq_pos j).1 (reductionGoodReduction_seq_pos j).2
  choose V _ _ hΔ _ _ hb using hcap
  exact S.hasGoodReduction_of_tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) (fun j => (V j).Y)
    (fun j => (reductionGoodReduction_seq_pos j).1) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j => (V j).isParameters)
    (reductionGoodReduction_tendsto_defect g S _ tendsto_one_div_add_atTop_nhds_zero_nat _ _ hΔ hb)

theorem reductionGoodReduction_mem_ideal_of_constantCoeff {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {g : MvPowerSeries σ k} (hg : MvPowerSeries.constantCoeff g = 0) {a : ℝ}
    (ha : ∀ s, a ≤ C.w s) (ha0 : 0 ≤ a) : g ∈ C.ideal a := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.mem_ideal_iff hφ]
  intro b hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hb
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    by_contra h
    have hu : IsUnit (φ g) := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)
    have hu' : IsUnit g := (isUnit_map_iff φ g).1 hu
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hg] at hu'
    exact not_isUnit_zero hu'
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hb0
  have h1 : (1 : ℝ) ≤ b s := by
    have : b s ≠ 0 := by simpa using hs
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  unfold exponentWeight
  calc a ≤ (b s : ℝ) * C.w s := by nlinarith [ha s]
    _ ≤ ∑ t, (b t : ℝ) * C.w t := Finset.single_le_sum (f := fun t => (b t : ℝ) * C.w t)
        (fun t _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg t)) (Finset.mem_univ s)

theorem reductionGoodReduction_le_centreValuation {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {g : MvPowerSeries σ k} {a : ℝ} (ha0 : 0 ≤ a) (h : g ∈ C.ideal a) :
    ((a : ℝ) : WithTop ℝ) ≤ centreValuation C g := by
  have h1 := C.le_value (a := ⟨a, ha0⟩) h
  rw [centreValuation_apply]
  have h2 := centreValuation_toWithTop_monotone h1
  convert h2 using 1
  exact (centreValuation_toWithTop_coe ⟨a, ha0⟩).symm

theorem reductionGoodReduction_roots_ge {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    (f : Polynomial (MvPowerSeries σ k)) (hf : f.Monic)
    (hW : f.map (MvPowerSeries.constantCoeff : MvPowerSeries σ k →+* k) = Polynomial.X ^ f.natDegree)
    (ν : RealValuation (RootClosure (MvPowerSeries σ k)))
    (hν : ∀ x, ν (algebraMap _ (RootClosure (MvPowerSeries σ k)) x) = centreValuation C x)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ s, a ≤ C.w s) :
    ∀ θ ∈ (f.map (algebraMap _ (RootClosure (MvPowerSeries σ k)))).roots,
      ((a / f.natDegree : ℝ) : WithTop ℝ) ≤ ν θ := by
  set L := FractionRing (MvPowerSeries σ k)
  set E := RootClosure (MvPowerSeries σ k)
  let v : RealValuation L := ν.comap (algebraMap L E)
  have hvw : ∀ x : L, ν (algebraMap L E x) = v x := fun x => rfl
  have hv : ∀ x : MvPowerSeries σ k, v (algebraMap _ L x) = centreValuation C x := by
    intro x
    rw [← hvw, ← IsScalarTower.algebraMap_apply, hν]
  set g := f.map (algebraMap (MvPowerSeries σ k) L) with hgdef
  have hg : g.Monic := hf.map _
  have hgE : g.map (algebraMap L E) = f.map (algebraMap _ E) := by
    rw [hgdef, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hs : (g.map (algebraMap L E)).Splits := IsAlgClosed.splits _
  have hdeg : g.natDegree = f.natDegree := hf.natDegree_map _
  have key := (weakNewton_roots_ge_iff v ν hvw hg hs (a / f.natDegree)).2 ?_
  · rw [hgE] at key
    exact key
  intro l hl
  rw [hdeg] at hl ⊢
  rw [hgdef, Polynomial.coeff_map, hv]
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp only [Nat.cast_zero, zero_mul, Nat.sub_zero]
    rw [hf.coeff_natDegree, AddValuation.map_one]
    simp
  · have hcc : MvPowerSeries.constantCoeff (f.coeff (f.natDegree - l)) = 0 := by
      have := congrArg (fun q => Polynomial.coeff q (f.natDegree - l)) hW
      simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at this
      rw [this, if_neg (by omega)]
    have hmem := reductionGoodReduction_mem_ideal_of_constantCoeff C hcc ha ha0
    refine le_trans ?_ (reductionGoodReduction_le_centreValuation C ha0 hmem)
    rw [WithTop.coe_le_coe]
    have hdpos : (0 : ℝ) < f.natDegree := by exact_mod_cast (lt_of_lt_of_le hl1 hl)
    have hlr : (l : ℝ) ≤ f.natDegree := by exact_mod_cast hl
    rw [mul_div_assoc']
    rw [div_le_iff₀ hdpos]
    nlinarith

theorem reductionGoodReduction_pow_bound (hp : 1 < p) (μ j : ℕ) :
    μ ≤ p ^ (j + μ) ∧ ((j : ℝ) + 1) ≤ ((p ^ (j + μ) : ℕ) : ℝ) := by
  have h := Nat.lt_pow_self hp (n := j + μ)
  constructor
  · omega
  · have : j + 1 ≤ p ^ (j + μ) := by
      rcases Nat.eq_zero_or_pos μ with h0 | h0
      · subst h0
        simpa using h
      · omega
    exact_mod_cast this

theorem reductionGoodReduction_tendsto_pow (hp : 1 < p) (μ : ℕ) :
    Filter.Tendsto (fun j : ℕ => (μ : ℝ) / ((p ^ (j + μ) : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (μ : ℝ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun j => by positivity)
    (fun j => ?_)
  have hb := (reductionGoodReduction_pow_bound hp μ j).2
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  show (μ : ℝ) / ((p ^ (j + μ) : ℕ) : ℝ) ≤ (μ : ℝ) * (1 / ((j : ℝ) + 1))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hj hb

theorem reductionGoodReduction_exists_translation_one [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hmN : m + 1 ≤ N) (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre)
    (hnot : ¬ (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)) (i : ι) :
    ∃ ĉ : S.Lam, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff ĉ) = 0 ∧
      S.io ĉ - c i ∈ S.centre.ideal 1 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hstep : ∀ j : ℕ, ∃ a : S.Ser, MvPowerSeries.constantCoeff a = 0 ∧ ∃ Δ : ℝ, 0 ≤ Δ ∧
      Δ ≤ 2 * (g.psi (S.filledWeights (1 / ((j : ℝ) + 1))) - g.psi S.centre.w) /
        (gaugeKappa (m + 1) * g.c ⟨m, by omega⟩) ∧
      ENNReal.ofReal (1 - Δ - (F.deg : ℝ) / ((p ^ (j + F.deg) : ℕ) : ℝ)) ≤
        (plusSetting (S.filled (1 / ((j : ℝ) + 1))) (c i) (reduction_const_isIntegral S F hW c hadm i)
          (reduction_const_nonunit S F hW c hadm i)).ubar
            (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a) := by
    intro j
    have hdj := reductionGoodReduction_seq_pos j
    obtain ⟨V, hV, hVw, hΔ, hbe, -, hb⟩ :=
      reductionGoodReduction_capped g hg hmN S F hW c hadm hnot hdj.1 hdj.2
    have hw' := reductionGoodReduction_filled_pos S hdj.1
    have hadm' := reductionGoodReduction_admissible_filled S F c hadm hdj.2
    obtain ⟨ν, hν⟩ := rootGaussValue_exists_extension
      (centreValuation (reductionShift V 0 le_rfl)) (fun x hx => by
        rw [centreValuation_apply]
        obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 ((reductionShift V 0 le_rfl).value_ne_top hx)
        rw [← hy]
        exact WithTop.coe_ne_top)
    set a0 : ℝ := Finset.univ.inf' Finset.univ_nonempty V.w with ha0def
    have ha0pos : 0 < a0 := by
      rw [ha0def, Finset.lt_inf'_iff]
      exact fun s _ => (hVw s).1
    have ha0le : ∀ s, a0 ≤ (reductionShift V 0 le_rfl).w s := by
      intro s
      show a0 ≤ V.w s + 0
      rw [add_zero]
      exact Finset.inf'_le _ (Finset.mem_univ s)
    have hdegpos : (0 : ℝ) < F.deg := by exact_mod_cast F.deg_pos
    set s₀ : ℝ := min 1 (a0 / F.deg) with hs₀def
    have hs₀ : 0 < s₀ := lt_min one_pos (div_pos ha0pos hdegpos)
    have hfm : ((F.f i).map S.red).Monic := (F.monic i).map _
    have hfdeg : ((F.f i).map S.red).natDegree = F.deg := by
      rw [(F.monic i).natDegree_map, F.natDegree_eq i]
    have hWi : ((F.f i).map S.red).map (MvPowerSeries.constantCoeff : S.Ser →+* S.k) =
        Polynomial.X ^ ((F.f i).map S.red).natDegree := by
      rw [hfdeg]
      exact hW i
    have hroots : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
        (s₀ : WithTop ℝ) ≤ ν (θ - algebraMap S.Ser (RootClosure S.Ser) 0) := by
      intro θ hθ
      rw [map_zero, sub_zero]
      have h := reductionGoodReduction_roots_ge (reductionShift V 0 le_rfl) _ hfm hWi ν hν ha0pos.le
        ha0le θ hθ
      rw [hfdeg] at h
      exact le_trans (WithTop.coe_le_coe.2 (min_le_right _ _)) h
    have hpb := reductionGoodReduction_pow_bound hp1 F.deg j
    obtain ⟨a', ha'0, -, hlift⟩ := reduction_exists_lift (S.filled (1 / ((j : ℝ) + 1))) hw' F hW c
      hadm' i V hV hVw hΔ hbe 0 le_rfl ν hν 0 (map_zero _) s₀ hs₀ (by rw [add_zero]; exact min_le_left _ _)
      hroots (j + F.deg) hpb.1
    rw [zero_add] at hlift
    exact ⟨a', ha'0, _, hΔ, hb, hlift⟩
  choose a ha0 Δ hΔ0 hΔb hlift using hstep
  have hΔt := reductionGoodReduction_tendsto_defect g S _ tendsto_one_div_add_atTop_nhds_zero_nat _ Δ
    hΔ0 hΔb
  have hlb : Filter.Tendsto (fun j : ℕ => 1 - Δ j - (F.deg : ℝ) / ((p ^ (j + F.deg) : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hΔt).sub (reductionGoodReduction_tendsto_pow hp1 F.deg)
    simpa using this
  exact reduction_exists_translation_of_lifts S F hW c hadm i (fun j : ℕ => 1 / ((j : ℝ) + 1))
    reductionGoodReduction_seq_pos tendsto_one_div_add_atTop_nhds_zero_nat a ha0 _ hlb hlift

theorem reductionGoodReduction_exists_translation [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hmN : m + 1 ≤ N) (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre)
    (hnot : ¬ (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)) :
    ∃ ĉ : ι → S.Lam,
      (∀ i, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff (ĉ i)) = 0) ∧
      ∀ i, S.io (ĉ i) - c i ∈ S.centre.ideal 1 := by
  choose ĉ h0 h1 using reductionGoodReduction_exists_translation_one g hg hmN S F hW c hadm hnot
  exact ⟨ĉ, h0, h1⟩

end MonicSystem

end LargeCharacteristic

end
