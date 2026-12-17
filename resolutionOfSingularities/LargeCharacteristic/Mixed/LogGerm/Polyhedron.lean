import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Mixed.LogGerm.Compare
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.Discrete

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Tau

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem logTau_smul (ε : Fin s → ℝ) {t : ℝ} (ht : 0 < t) :
    logTau D e x Y w (t • ε) = ENNReal.ofReal t * logTau D e x Y w ε := by
  unfold logTau
  apply le_antisymm
  · refine iSup₂_le fun r hr => iSup_le fun hm => ?_
    have hrt : 0 < r / t := div_pos hr ht
    have hmem : (r / t)⁻¹ • ε ∈ logOmega (e := e) x Y w := by
      have h1 : (r / t)⁻¹ • ε = r⁻¹ • (t • ε) := by
        rw [smul_smul, inv_div, div_eq_inv_mul]
      rw [h1]; exact hm
    have h2 : ENNReal.ofReal r = ENNReal.ofReal t * ENNReal.ofReal (r / t) := by
      rw [← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']
    rw [h2]
    gcongr
    exact le_iSup₂_of_le (r / t) hrt (le_iSup_of_le hmem le_rfl)
  · simp_rw [ENNReal.mul_iSup]
    refine iSup₂_le fun r hr => iSup_le fun hm => ?_
    have htr : 0 < t * r := mul_pos ht hr
    have hmem : (t * r)⁻¹ • (t • ε) ∈ logOmega (e := e) x Y w := by
      have h1 : (t * r)⁻¹ • (t • ε) = r⁻¹ • ε := by
        rw [smul_smul, mul_inv, mul_comm t⁻¹ r⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
      rw [h1]; exact hm
    rw [← ENNReal.ofReal_mul ht.le]
    exact le_iSup₂_of_le (t * r) htr (le_iSup_of_le hmem le_rfl)

theorem logTau_mono {ε ε' : Fin s → ℝ} (h : ∀ j, ε j ≤ ε' j) :
    logTau D e x Y w ε ≤ logTau D e x Y w ε' := by
  unfold logTau
  refine iSup₂_le fun t ht => iSup_le fun hm => ?_
  refine le_iSup₂_of_le t ht (le_iSup_of_le ?_ le_rfl)
  have hδ : ∀ j, 0 ≤ (t⁻¹ • (ε' - ε)) j := fun j => by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (h j))
  have := logOmega_add_nonneg (e := e) (x := x) (Y := Y) (w := w) hm hδ
  convert this using 1
  ext j
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem logTau_one_le_iff (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    {ε : Fin s → ℝ} (hε : ∀ j, 0 < ε j) :
    ε ∈ logOmega (e := e) x Y w ↔ 1 ≤ logTau D e x Y w ε := by
  constructor
  · intro hm
    unfold logTau
    refine le_iSup₂_of_le 1 one_pos (le_iSup_of_le (by simpa using hm) ?_)
    simp
  · intro h1
    have hin : ∀ r : ℝ, 0 < r → r < 1 → r⁻¹ • ε ∈ logOmega (e := e) x Y w := by
      intro r hr hr1
      have hlt : ENNReal.ofReal r < logTau D e x Y w ε :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_one).2 hr1) h1
      unfold logTau at hlt
      obtain ⟨t, hlt⟩ := lt_iSup_iff.1 hlt
      obtain ⟨ht, hlt⟩ := lt_iSup_iff.1 hlt
      obtain ⟨hm, hlt⟩ := lt_iSup_iff.1 hlt
      have hrt : r < t := (ENNReal.ofReal_lt_ofReal_iff ht).1 hlt
      have hδ : ∀ j, 0 ≤ ((r⁻¹ - t⁻¹) • ε) j := fun j => by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (sub_nonneg.2 (inv_anti₀ hr hrt.le)) (hε j).le
      have := logOmega_add_nonneg (e := e) (x := x) (Y := Y) (w := w) hm hδ
      convert this using 1
      ext j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hT : Filter.Tendsto (fun r : ℝ => r⁻¹ • ε) (nhdsWithin 1 (Set.Iio 1)) (nhds ε) := by
      have : Filter.Tendsto (fun r : ℝ => r⁻¹ • ε) (nhds 1) (nhds ((1 : ℝ)⁻¹ • ε)) :=
        (Filter.tendsto_id.inv₀ one_ne_zero).smul_const ε
      simpa using this.mono_left nhdsWithin_le_nhds
    refine (logOmega_isClosed g hD hL).mem_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact hin r hr.1 hr.2

private theorem logTau_toReal_le (hfin : ∀ ε : Fin s → ℝ, (∀ j, 0 < ε j) → logTau D e x Y w ε ≠ ⊤)
    {ε ε' : Fin s → ℝ} (hε' : ∀ j, 0 < ε' j) {c : ℝ} (hc : 0 < c) (h : ∀ j, ε j ≤ c * ε' j) :
    (logTau D e x Y w ε).toReal ≤ c * (logTau D e x Y w ε').toReal := by
  have h1 : logTau D e x Y w ε ≤ ENNReal.ofReal c * logTau D e x Y w ε' := by
    rw [← logTau_smul ε' hc]
    exact logTau_mono (fun j => by simpa [smul_eq_mul] using h j)
  have hne : ENNReal.ofReal c * logTau D e x Y w ε' ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin ε' hε')
  have := ENNReal.toReal_mono hne h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at this

theorem logTau_continuousOn (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    {ε₀ : Fin s → ℝ} (hε₀ : ∀ j, 0 < ε₀ j) (hfin : logTau D e x Y w ε₀ ≠ ⊤) :
    (∀ ε : Fin s → ℝ, (∀ j, 0 < ε j) → logTau D e x Y w ε ≠ ⊤) ∧
      ContinuousOn (fun ε => (logTau D e x Y w ε).toReal) {ε | ∀ j, 0 < ε j} := by
  have hall : ∀ ε : Fin s → ℝ, (∀ j, 0 < ε j) → logTau D e x Y w ε ≠ ⊤ := by
    intro ε hε
    set c : ℝ := 1 + ∑ j, ε j / ε₀ j with hc
    have hc0 : 0 < c := by
      have : 0 ≤ ∑ j, ε j / ε₀ j := Finset.sum_nonneg fun j _ => (div_pos (hε j) (hε₀ j)).le
      linarith
    have hle : ∀ j, ε j ≤ (c • ε₀) j := fun j => by
      have h1 : ε j / ε₀ j ≤ ∑ k, ε k / ε₀ k :=
        Finset.single_le_sum (f := fun k => ε k / ε₀ k)
          (fun k _ => (div_pos (hε k) (hε₀ k)).le) (Finset.mem_univ j)
      have h2 : ε j / ε₀ j ≤ c := by linarith
      simp only [Pi.smul_apply, smul_eq_mul]
      rwa [div_le_iff₀ (hε₀ j)] at h2
    refine ne_top_of_le_ne_top ?_ (logTau_mono hle)
    rw [logTau_smul ε₀ hc0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  refine ⟨hall, ?_⟩
  intro ε' hε'
  have hε'p : ∀ j, 0 < ε' j := hε'
  set T : (Fin s → ℝ) → ℝ := fun ε => (logTau D e x Y w ε).toReal with hT
  set c : (Fin s → ℝ) → ℝ := fun ε => 1 + ∑ j, |ε j - ε' j| / ε' j with hcdef
  set c' : (Fin s → ℝ) → ℝ := fun ε => 1 + ∑ j, |ε j - ε' j| / ε j with hc'def
  have hc1 : Filter.Tendsto c (nhdsWithin ε' {ε | ∀ j, 0 < ε j}) (nhds 1) := by
    have : Filter.Tendsto c (nhds ε') (nhds (c ε')) := by
      refine Continuous.tendsto ?_ ε'
      refine continuous_const.add (continuous_finsetSum (Finset.univ : Finset (Fin s)) fun j _ => ?_)
      change Continuous (fun ε : Fin s → ℝ => |ε j - ε' j| / ε' j)
      fun_prop
    have hv : c ε' = 1 := by simp [hcdef]
    rw [hv] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hc'1 : Filter.Tendsto c' (nhdsWithin ε' {ε | ∀ j, 0 < ε j}) (nhds 1) := by
    have : Filter.Tendsto c' (nhds ε') (nhds (1 + ∑ j, |ε' j - ε' j| / ε' j)) := by
      refine tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => ?_)
      refine Filter.Tendsto.div ?_ ((continuous_apply j).tendsto ε') (hε'p j).ne'
      exact (((continuous_apply j).sub continuous_const).abs).tendsto ε'
    simp only [sub_self, abs_zero, zero_div, Finset.sum_const_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hup : ∀ ε ∈ {ε : Fin s → ℝ | ∀ j, 0 < ε j}, T ε ≤ c ε * T ε' := by
    intro ε hε
    have hcpos : 0 < c ε := by
      have : 0 ≤ ∑ j, |ε j - ε' j| / ε' j :=
        Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hε'p j).le
      simp only [hcdef]; linarith
    refine logTau_toReal_le hall hε'p hcpos fun j => ?_
    have h1 : |ε j - ε' j| / ε' j ≤ ∑ k, |ε k - ε' k| / ε' k :=
      Finset.single_le_sum (f := fun k => |ε k - ε' k| / ε' k)
        (fun k _ => div_nonneg (abs_nonneg _) (hε'p k).le) (Finset.mem_univ j)
    have h2 : ε j - ε' j ≤ |ε j - ε' j| := le_abs_self _
    have h3 : |ε j - ε' j| = |ε j - ε' j| / ε' j * ε' j :=
      (div_mul_cancel₀ _ (hε'p j).ne').symm
    have h4 : |ε j - ε' j| / ε' j * ε' j ≤ (∑ k, |ε k - ε' k| / ε' k) * ε' j :=
      mul_le_mul_of_nonneg_right h1 (hε'p j).le
    simp only [hcdef]
    nlinarith
  have hlow : ∀ ε ∈ {ε : Fin s → ℝ | ∀ j, 0 < ε j}, T ε' / c' ε ≤ T ε := by
    intro ε hε
    have hεp : ∀ j, 0 < ε j := hε
    have hcpos : 0 < c' ε := by
      have : 0 ≤ ∑ j, |ε j - ε' j| / ε j :=
        Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hεp j).le
      simp only [hc'def]; linarith
    rw [div_le_iff₀ hcpos, mul_comm]
    refine logTau_toReal_le hall hεp hcpos fun j => ?_
    have h1 : |ε j - ε' j| / ε j ≤ ∑ k, |ε k - ε' k| / ε k :=
      Finset.single_le_sum (f := fun k => |ε k - ε' k| / ε k)
        (fun k _ => div_nonneg (abs_nonneg _) (hεp k).le) (Finset.mem_univ j)
    have h2 : ε' j - ε j ≤ |ε j - ε' j| := by rw [abs_sub_comm]; exact le_abs_self _
    have h3 : |ε j - ε' j| = |ε j - ε' j| / ε j * ε j :=
      (div_mul_cancel₀ _ (hεp j).ne').symm
    have h4 : |ε j - ε' j| / ε j * ε j ≤ (∑ k, |ε k - ε' k| / ε k) * ε j :=
      mul_le_mul_of_nonneg_right h1 (hεp j).le
    simp only [hc'def]
    nlinarith
  have hA : Filter.Tendsto (fun ε => T ε' / c' ε) (nhdsWithin ε' {ε | ∀ j, 0 < ε j})
      (nhds (T ε')) := by
    have := (tendsto_const_nhds (x := T ε')).div hc'1 one_ne_zero
    rw [div_one] at this
    exact this
  have hB : Filter.Tendsto (fun ε => c ε * T ε') (nhdsWithin ε' {ε | ∀ j, 0 < ε j})
      (nhds (T ε')) := by
    simpa using hc1.mul_const (T ε')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hB
    (eventually_nhdsWithin_of_forall hlow) (eventually_nhdsWithin_of_forall hup)

private theorem logPoint_limit {s a μ : ℕ} (w : Fin a → ℝ) (hw : ∀ j, 0 < w j)
    (ε : Fin s → ℝ) (hε : ∀ j, 0 < ε j) {t : ℝ} (ht : 0 < t)
    (H : ∀ t' : ℚ, t < t' → (t' : ℝ) < t + 1 → ∃ (γ : Fin s → ℕ) (l : ℕ) (b : Fin a → ℕ) (σ : ℝ),
      1 ≤ l ∧ l ≤ μ ∧ t / t' ≤ σ ∧ σ < 1 ∧
        (l : ℝ) * σ = ∑ j, (b j : ℝ) * w j + (∑ j, (γ j : ℝ) * ε j) / t') :
    ∃ (γ : Fin s → ℕ) (l : ℕ) (b : Fin a → ℕ), γ ≠ 0 ∧ 1 ≤ l ∧ l ≤ μ ∧
      ∑ j, (b j : ℝ) * w j < l ∧
      t = (∑ j, (γ j : ℝ) * ε j) / ((l : ℝ) - ∑ j, (b j : ℝ) * w j) := by

  obtain ⟨K, hK⟩ := exists_nat_gt (∑ j, (μ : ℝ) / w j + ∑ j, (μ : ℝ) * (t + 1) / ε j)
  have hKw : ∀ j, (μ : ℝ) / w j < K := fun j => by
    have h1 : (μ : ℝ) / w j ≤ ∑ j, (μ : ℝ) / w j :=
      Finset.single_le_sum (f := fun j => (μ : ℝ) / w j)
        (fun k _ => div_nonneg (Nat.cast_nonneg _) (hw k).le) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, (μ : ℝ) * (t + 1) / ε j :=
      Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hε k).le
    linarith
  have hKe : ∀ j, (μ : ℝ) * (t + 1) / ε j < K := fun j => by
    have h1 : (μ : ℝ) * (t + 1) / ε j ≤ ∑ j, (μ : ℝ) * (t + 1) / ε j :=
      Finset.single_le_sum (f := fun j => (μ : ℝ) * (t + 1) / ε j)
        (fun k _ => div_nonneg (by positivity) (hε k).le) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, (μ : ℝ) / w j :=
      Finset.sum_nonneg fun k _ => div_nonneg (Nat.cast_nonneg _) (hw k).le
    linarith

  let T := (Fin s → Fin K) × Fin (μ + 1) × (Fin a → Fin K)
  let Bf : T → ℝ := fun τr => ∑ j, ((τr.2.2 j : ℕ) : ℝ) * w j
  let Gf : T → ℝ := fun τr => ∑ j, ((τr.1 j : ℕ) : ℝ) * ε j
  let Lf : T → ℝ := fun τr => ((τr.2.1 : ℕ) : ℝ)
  by_contra hno
  have hbad : ∀ τr : T, 1 ≤ (τr.2.1 : ℕ) → Bf τr < Lf τr → Lf τr ≠ Bf τr + Gf τr / t := by
    intro τr hl hB heq
    apply hno
    refine ⟨fun j => τr.1 j, τr.2.1, fun j => τr.2.2 j, ?_, hl, Nat.lt_succ_iff.1 τr.2.1.2, hB, ?_⟩
    · intro hγ
      have hG : Gf τr = 0 := by
        simp only [Gf]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ((τr.1 j : ℕ)) = 0 := congrFun hγ j
        simp [this]
      rw [hG, zero_div, add_zero] at heq
      exact absurd heq hB.ne'
    · have hLB : Lf τr - Bf τr ≠ 0 := sub_ne_zero.2 hB.ne'
      show t = Gf τr / (Lf τr - Bf τr)
      rw [eq_div_iff hLB]
      have : Gf τr / t = Lf τr - Bf τr := by linarith
      field_simp at this
      linarith

  have hev : ∀ τr : T, ∀ᶠ t' in nhdsWithin t (Set.Ioi t), ¬ (1 ≤ (τr.2.1 : ℕ) ∧
      ∃ σ : ℝ, t / t' ≤ σ ∧ σ < 1 ∧ Lf τr * σ = Bf τr + Gf τr / t') := by
    intro τr
    have hG0 : 0 ≤ Gf τr := Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (hε j).le
    by_cases hl : 1 ≤ (τr.2.1 : ℕ)
    · have hLpos : 0 < Lf τr := by simp only [Lf]; exact_mod_cast hl
      by_cases hB : Bf τr < Lf τr
      · have hne := hbad τr hl hB
        have hcont : Filter.Tendsto (fun t' : ℝ => (Bf τr + Gf τr / t') / Lf τr)
            (nhdsWithin t (Set.Ioi t)) (nhds ((Bf τr + Gf τr / t) / Lf τr)) := by
          refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
          exact ((tendsto_const_nhds.add (tendsto_const_nhds.div Filter.tendsto_id ht.ne'))).div_const _
        have hrat : Filter.Tendsto (fun t' : ℝ => t / t') (nhdsWithin t (Set.Ioi t)) (nhds 1) := by
          have : Filter.Tendsto (fun t' : ℝ => t / t') (nhds t) (nhds (t / t)) :=
            tendsto_const_nhds.div Filter.tendsto_id ht.ne'
          rw [div_self ht.ne'] at this
          exact this.mono_left nhdsWithin_le_nhds
        rcases lt_or_gt_of_ne (show (Bf τr + Gf τr / t) / Lf τr ≠ 1 by
          rw [Ne, div_eq_one_iff_eq hLpos.ne']
          exact fun h => hne h.symm) with hlt | hgt
        · have h1 := hcont.eventually (gt_mem_nhds (show (Bf τr + Gf τr / t) / Lf τr <
            ((Bf τr + Gf τr / t) / Lf τr + 1) / 2 by linarith))
          have h2 := hrat.eventually (lt_mem_nhds (show ((Bf τr + Gf τr / t) / Lf τr + 1) / 2 < 1 by
            linarith))
          filter_upwards [h1, h2] with t' h1 h2
          rintro ⟨_, σ, hσ1, _, hσ3⟩
          have : σ = (Bf τr + Gf τr / t') / Lf τr := by
            rw [eq_div_iff hLpos.ne', mul_comm]; exact hσ3
          rw [this] at hσ1
          linarith
        · have h1 := hcont.eventually (lt_mem_nhds hgt)
          filter_upwards [h1] with t' h1
          rintro ⟨_, σ, _, hσ2, hσ3⟩
          have : σ = (Bf τr + Gf τr / t') / Lf τr := by
            rw [eq_div_iff hLpos.ne', mul_comm]; exact hσ3
          rw [this] at hσ2
          linarith
      · filter_upwards [self_mem_nhdsWithin] with t' (ht' : t < t')
        rintro ⟨_, σ, _, hσ2, hσ3⟩
        have ht'0 : 0 < t' := lt_trans ht ht'
        have : 0 ≤ Gf τr / t' := div_nonneg hG0 ht'0.le
        have : Lf τr * σ < Lf τr := by nlinarith
        linarith
    · exact Filter.Eventually.of_forall fun t' h => hl h.1
  have hall := Filter.eventually_all.2 hev
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (show t < u from hu) (show t < t + 1 by linarith))
  have hq2u : (q : ℝ) < u := lt_of_lt_of_le hq2 (min_le_left _ _)
  have hq2t : (q : ℝ) < t + 1 := lt_of_lt_of_le hq2 (min_le_right _ _)
  obtain ⟨γ, l, b, σ, hl1, hlμ, hσ1, hσ2, hσ3⟩ := H q hq1 hq2t
  have hq0 : (0 : ℝ) < q := lt_trans ht hq1
  have hσpos : 0 < σ := lt_of_lt_of_le (div_pos ht hq0) hσ1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hlμ' : (l : ℝ) ≤ μ := by exact_mod_cast hlμ
  have hlσ : (l : ℝ) * σ < μ := by nlinarith
  have hB0 : ∀ j, 0 ≤ (b j : ℝ) * w j := fun j => mul_nonneg (Nat.cast_nonneg _) (hw j).le
  have hG0 : ∀ j, 0 ≤ (γ j : ℝ) * ε j := fun j => mul_nonneg (Nat.cast_nonneg _) (hε j).le
  have hBs : 0 ≤ ∑ j, (b j : ℝ) * w j := Finset.sum_nonneg fun j _ => hB0 j
  have hGs : 0 ≤ ∑ j, (γ j : ℝ) * ε j := Finset.sum_nonneg fun j _ => hG0 j
  have hGq : 0 ≤ (∑ j, (γ j : ℝ) * ε j) / q := div_nonneg hGs hq0.le
  have hbK : ∀ j, b j < K := fun j => by
    have h1 : (b j : ℝ) * w j ≤ ∑ j, (b j : ℝ) * w j :=
      Finset.single_le_sum (f := fun j => (b j : ℝ) * w j) (fun k _ => hB0 k) (Finset.mem_univ j)
    have h2 : (b j : ℝ) * w j < μ := by linarith
    have h3 : (b j : ℝ) < μ / w j := by rw [lt_div_iff₀ (hw j)]; exact h2
    exact_mod_cast lt_trans h3 (hKw j)
  have hγK : ∀ j, γ j < K := fun j => by
    have h1 : (γ j : ℝ) * ε j ≤ ∑ j, (γ j : ℝ) * ε j :=
      Finset.single_le_sum (f := fun j => (γ j : ℝ) * ε j) (fun k _ => hG0 k) (Finset.mem_univ j)
    have h2 : (∑ j, (γ j : ℝ) * ε j) / q < μ := by linarith
    rw [div_lt_iff₀ hq0] at h2
    have h3 : (γ j : ℝ) * ε j < μ * (t + 1) := by
      have : (μ : ℝ) * q ≤ μ * (t + 1) := mul_le_mul_of_nonneg_left hq2t.le (Nat.cast_nonneg _)
      linarith
    have h4 : (γ j : ℝ) < μ * (t + 1) / ε j := by rw [lt_div_iff₀ (hε j)]; exact h3
    exact_mod_cast lt_trans h4 (hKe j)
  let τr : T := (fun j => ⟨γ j, hγK j⟩, ⟨l, Nat.lt_succ_of_le hlμ⟩, fun j => ⟨b j, hbK j⟩)
  exact hsub ⟨hq1, hq2u⟩ τr ⟨hl1, σ, hσ1, hσ2, hσ3⟩

theorem logPoint_not_mem_minimal (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) :
    ∀ k, ∀ P ∈ minimalPrimes D, Fin.append Y e k ∉ P := by
  have := hD.isNoetherianRing
  obtain ⟨M, hM⟩ := logOmega_const_mem g hD hL
  set c : ℝ := max M 1 with hcdef
  have hc : (fun _ => c) ∈ logOmega (e := e) x Y w := hM c (le_max_left _ _)
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨hrad, _, _, _, hht⟩ := logOmega_centre_isPrime g hD hL hc
  intro k P₀ hP₀ hk
  have h1 := hht P₀ hP₀
  have hfilter : (Finset.univ.filter fun j : Fin s => (0 : ℝ) < (fun _ => c) j).card = s := by
    simp [hcpos]
  rw [hfilter] at h1
  set I := Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, (0 : ℝ) < (fun _ => c) j ∧ z = e j})
    with hI
  set J := I.map (Ideal.Quotient.mk P₀) with hJ
  set S : Finset (D ⧸ P₀) :=
    (Finset.univ.image fun k' => Ideal.Quotient.mk P₀ (Fin.append Y e k')).erase 0 with hS
  have h0mem : (0 : D ⧸ P₀) ∈ Finset.univ.image fun k' => Ideal.Quotient.mk P₀ (Fin.append Y e k') :=
    Finset.mem_image.2 ⟨k, Finset.mem_univ _, Ideal.Quotient.eq_zero_iff_mem.2 hk⟩
  have hcard : S.card + 1 ≤ a + s := by
    rw [hS, Finset.card_erase_add_one h0mem]
    refine le_trans Finset.card_image_le ?_
    simp
  have hgen : ∀ y ∈ Set.range Y ∪ {z | ∃ j, (0 : ℝ) < (fun _ => c) j ∧ z = e j},
      Ideal.Quotient.mk P₀ y ∈ Ideal.span (S : Set (D ⧸ P₀)) := by
    intro y hy
    have hk' : ∃ k', Fin.append Y e k' = y := by
      rcases hy with ⟨j, rfl⟩ | ⟨j, _, rfl⟩
      · exact ⟨Fin.castAdd s j, Fin.append_left _ _ _⟩
      · exact ⟨Fin.natAdd a j, Fin.append_right _ _ _⟩
    obtain ⟨k', rfl⟩ := hk'
    by_cases h0 : Ideal.Quotient.mk P₀ (Fin.append Y e k') = 0
    · rw [h0]; exact Ideal.zero_mem _
    · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_erase.2
        ⟨h0, Finset.mem_image.2 ⟨k', Finset.mem_univ _, rfl⟩⟩))
  have hJle : J ≤ (Ideal.span (S : Set (D ⧸ P₀))).radical := by
    rw [hJ, hrad]
    refine le_trans (Ideal.map_radical_le _) (Ideal.radical_mono ?_)
    rw [Ideal.map_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hgen y hy
  have hSJ : Ideal.span (S : Set (D ⧸ P₀)) ≤ J := by
    refine Ideal.span_le.2 fun z hz => ?_
    obtain ⟨_, hz1⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hz)
    obtain ⟨k', _, rfl⟩ := Finset.mem_image.1 hz1
    rw [hJ]
    refine Ideal.mem_map_of_mem _ ?_
    rw [hI]
    refine Ideal.subset_span ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k'
    · rw [Fin.append_left]; exact Or.inl (Or.inr ⟨j, rfl⟩)
    · rw [Fin.append_right]; exact Or.inr ⟨j, hcpos, rfl⟩
  have hJne : J ≠ ⊤ := by
    intro h
    rw [h, Ideal.height_top] at h1
    exact ENat.top_ne_natCast _ h1
  obtain ⟨Mx, hMx, hJMx⟩ := Ideal.exists_le_maximal J hJne
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le (J := Mx) (le_trans hSJ hJMx)
  have hQp : Q.IsPrime := hQ.1.1
  have hJQ : J ≤ Q := le_trans hJle ((Ideal.IsPrime.radical_le_iff hQp).2 hQ.1.2)
  have h2 : J.height ≤ S.card :=
    le_trans (Ideal.height_mono hJQ) (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ)
  rw [h1] at h2
  have h3 : a + s ≤ S.card := by exact_mod_cast h2
  omega

private theorem logPoint_commonDen {k : ℕ} (q : Fin k → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ K : ℕ, 0 < K ∧ ∃ n : Fin k → ℕ, ∀ i, (q i : ℝ) = (n i : ℝ) / K := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos,
    fun i => (q i).num.toNat * ∏ j ∈ Finset.univ.erase i, (q j).den, fun i => ?_⟩
  have hnum : ((q i).num.toNat : ℤ) = (q i).num := Int.toNat_of_nonneg (Rat.num_nonneg.2 (hq i))
  have hsplit : ∏ j, (q j).den = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hP : (0 : ℝ) < ∏ j ∈ Finset.univ.erase i, ((q j).den : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast (q j).den_pos
  rw [hsplit]
  push_cast
  rw [mul_div_mul_right _ _ hP.ne']
  have h2 : (((q i).num.toNat : ℕ) : ℝ) = ((q i).num : ℝ) := by exact_mod_cast hnum
  rw [h2, Rat.cast_def]

private theorem logPoint_discrete (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    (ω : Fin (a + s) → ℚ) (hω : ∀ k, 0 ≤ ω k) {h : D} (hh : h ≠ 0) :
    ∃ α : ℚ, ∀ ρ : ℝ, h ∈ valuativeLevel (Fin.append Y e) (fun k => (ω k : ℝ)) ρ ↔ ρ ≤ α := by
  have := hD.isNoetherianRing
  have := hD.isReduced
  have := hD.isAdicComplete
  obtain ⟨K, hK, n, hn⟩ := logPoint_commonDen ω hω
  have hz : ∀ k, Fin.append Y e k ∈ maximalIdeal D := fun k => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left, ← hL.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      exact hD.mem_maximalIdeal j
  obtain ⟨α, -, hα⟩ := logLevel_discrete (Fin.append Y e) hz (logPoint_not_mem_minimal g hD hL) n hh
  refine ⟨α / K, fun ρ => ?_⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hw : (fun k => (ω k : ℝ)) = (1 / (K : ℝ)) • (fun k => (n k : ℝ)) := by
    funext k
    simp [hn k, div_eq_inv_mul]
  rw [hw, valuativeLevel_smul_weights _ _ _ (by positivity), hα]
  push_cast
  rw [div_div_eq_mul_div, div_one, le_div_iff₀ hKpos]

private theorem logPoint_rescale {h : D} {ε' : Fin s → ℝ}
    (hw : ∀ j, 0 ≤ (w j : ℝ)) {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t')
    (hh : h ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) (t⁻¹ • ε')) 1) :
    h ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) (t'⁻¹ • ε')) (t / t') := by
  intro v hv h0 r hr hzr
  have ht' : 0 < t' := lt_of_lt_of_le ht htt
  have hrr : 0 ≤ t / t' * r := mul_nonneg (div_nonneg ht.le ht'.le) hr
  have := hh v hv h0 (t / t' * r) hrr (fun k => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · have h1 := hzr (Fin.castAdd s j)
      simp only [Fin.append_left] at h1 ⊢
      refine le_trans (WithTop.coe_le_coe.2 ?_) h1
      have h2 : t / t' * r ≤ r := by
        have : t / t' ≤ 1 := (div_le_one ht').2 htt
        nlinarith
      exact mul_le_mul_of_nonneg_left h2 (hw j)
    · have h1 := hzr (Fin.natAdd a j)
      simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have e : t⁻¹ * ε' j * (t / t' * r) = t'⁻¹ * ε' j * r := by
        field_simp
      rw [e]
      exact h1)
  simpa [one_mul] using this

private theorem logPoint_at (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    (ε : Fin s → ℚ) (hε : ∀ j, 0 < ε j) (j₀ : Fin s) {t : ℝ} (ht : 0 < t)
    (hin : t⁻¹ • (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w)
    (t' : ℚ) (htt : t < t')
    (hout : (t' : ℝ)⁻¹ • (fun j => (ε j : ℝ)) ∉ logOmega (e := e) x Y w) :
    ∃ (γ : Fin s → ℕ) (l : ℕ) (b : Fin a → ℕ) (σ : ℝ), 1 ≤ l ∧ l ≤ logMu D e ∧ t / t' ≤ σ ∧
      σ < 1 ∧ (l : ℝ) * σ = ∑ j, (b j : ℝ) * (w j : ℝ) + (∑ j, (γ j : ℝ) * (ε j : ℝ)) / t' := by
  have ht' : (0 : ℝ) < t' := lt_trans ht htt
  have ht'q : (0 : ℚ) < t' := by exact_mod_cast ht'
  set ωq : Fin (a + s) → ℚ := Fin.append w (fun j => ε j / t') with hωq
  have hωpos : ∀ k, 0 < ωq k := fun k => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [hωq, Fin.append_left]; exact (hL.2.2.1 j).1
    · rw [hωq, Fin.append_right]; exact div_pos (hε j) ht'q
  have hωR : (fun k => (ωq k : ℝ)) =
      Fin.append (fun j => (w j : ℝ)) ((t' : ℝ)⁻¹ • fun j => (ε j : ℝ)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [hωq, Fin.append_left]
    · simp [hωq, Fin.append_right, div_eq_mul_inv, mul_comm]
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ∉ valuativeLevel (Fin.append Y e) (fun k => (ωq k : ℝ)) 1 := by
    by_contra hno
    push Not at hno
    apply hout
    refine ⟨fun j => ?_, fun i => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht'.le) (by exact_mod_cast (hε j).le)
    · rw [← hωR]; exact hno i
  have hα : ∀ i, ∃ α : ℚ, x i ≠ 0 → ∀ ρ : ℝ,
      x i ∈ valuativeLevel (Fin.append Y e) (fun k => (ωq k : ℝ)) ρ ↔ ρ ≤ α := by
    intro i
    by_cases h : x i = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨α, hα⟩ := logPoint_discrete g hD hL ωq (fun k => (hωpos k).le) h
      exact ⟨α, fun _ => hα⟩
  choose α hα using hα
  have hx0 : x i₀ ≠ 0 := fun h => hi₀ (h ▸ Ideal.zero_mem _)
  obtain ⟨i₁, hi₁S, hi₁min⟩ := Finset.exists_min_image (Finset.univ.filter fun i => x i ≠ 0) α
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
  have hx1 : x i₁ ≠ 0 := (Finset.mem_filter.1 hi₁S).2
  set σq := α i₁ with hσqdef
  have hlev : ∀ i, x i ∈ valuativeLevel (Fin.append Y e) (fun k => (ωq k : ℝ)) σq := by
    intro i
    by_cases h : x i = 0
    · rw [h]; exact Ideal.zero_mem _
    · exact (hα i h σq).2 (by exact_mod_cast hi₁min i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have hnot : ∀ ρ : ℝ, (σq : ℝ) < ρ →
      x i₁ ∉ valuativeLevel (Fin.append Y e) (fun k => (ωq k : ℝ)) ρ :=
    fun ρ hρ hm => absurd ((hα i₁ hx1 ρ).1 hm) (not_le.2 hρ)
  have hσ1 : (σq : ℝ) < 1 := by
    have h1 : ¬ ((1 : ℝ) ≤ α i₀) := fun h => hi₀ ((hα i₀ hx0 1).2 h)
    have h2 : (σq : ℝ) ≤ α i₀ := by
      exact_mod_cast hi₁min i₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩)
    linarith [not_le.1 h1]
  have hσt : t / t' ≤ σq := by
    have h1 : x i₁ ∈ valuativeLevel (Fin.append Y e) (fun k => (ωq k : ℝ)) (t / t') := by
      rw [hωR]
      exact logPoint_rescale (fun j => by exact_mod_cast (hL.2.2.1 j).1.le) ht htt.le (hin.2 i₁)
    exact (hα i₁ hx1 _).1 h1
  have hσpos : (0 : ℝ) < σq := lt_of_lt_of_le (div_pos ht ht') hσt
  have hσq : (0 : ℚ) < σq := by exact_mod_cast hσpos
  have hσne : (σq : ℝ) ≠ 0 := hσpos.ne'
  obtain ⟨K, hK, n, hn⟩ := logPoint_commonDen (fun k => ωq k / σq)
    (fun k => div_nonneg (hωpos k).le hσq.le)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := hKR.ne'
  set nY : Fin a → ℕ := fun j => n (Fin.castAdd s j) with hnY
  set nE : Fin s → ℕ := fun j => n (Fin.natAdd a j) with hnE
  have hωn : ∀ k, (ωq k : ℝ) = ((σq : ℝ) / K) * n k := fun k => by
    have h1 := hn k
    push_cast at h1
    rw [div_eq_iff hσne] at h1
    rw [h1]
    field_simp
  have hnpos : ∀ k, 0 < n k := fun k => by
    have h1 : (0 : ℝ) < ωq k := by exact_mod_cast hωpos k
    rw [hωn k] at h1
    exact_mod_cast (mul_pos_iff_of_pos_left (div_pos hσpos hKR)).1 h1
  have hlevN : ∀ (h : D) (ρ : ℝ),
      h ∈ valuativeLevel (Fin.append Y e) (fun k => (ωq k : ℝ)) ρ ↔
        h ∈ valuativeLevel (Fin.append Y e)
          (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) (ρ * K / σq) := by
    intro h ρ
    have e1 : (fun k => (ωq k : ℝ)) =
        ((σq : ℝ) / K) • (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) := by
      funext k
      rw [hωn k]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp [hnY, Fin.append_left]
      · simp [hnE, Fin.append_right]
    rw [e1, valuativeLevel_smul_weights _ _ _ (div_pos hσpos hKR),
      show ρ / ((σq : ℝ) / K) = ρ * K / σq by field_simp]
  have hcone : IsLogConeData (e := e) p₀ N₀ x Y u K nY nE := by
    refine ⟨hD, IsLogGermLift.isLogPreLift g hD hL, hK, fun j => hnpos _, fun i => ?_,
      Or.inl ⟨j₀, hnpos _⟩⟩
    have h1 := (hlevN (x i) σq).1 (hlev i)
    rwa [show (σq : ℝ) * K / σq = K by field_simp] at h1
  obtain ⟨hprime, -⟩ := logConeBase_equiv hcone
  have : (RingHom.ker (algebraMap D (logGr x Y e K nY nE))).IsPrime := hprime
  have : IsDomain (logConeBase x Y e K nY nE) := Ideal.Quotient.isDomain _
  obtain ⟨F, hF, -, hhom, hX⟩ := logCone_exists_system hcone
  have hdeg : F.deg = logMu D e := hF.deg_eq.trans (logCone_rank hcone)
  have hne : F.f i₁ ≠ Polynomial.X ^ F.deg := by
    intro h
    obtain ⟨N', hN', hmem⟩ := (hX i₁).1 h
    refine hnot (N' * σq / K) ?_ ((hlevN (x i₁) _).2 ?_)
    · rw [lt_div_iff₀ hKR]
      nlinarith
    · rwa [show N' * (σq : ℝ) / K * K / σq = N' by field_simp]
  obtain ⟨k, hk, hcoef⟩ : ∃ k < F.deg, (F.f i₁).coeff k ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hne
    have hm := (F.monic i₁).as_sum
    rw [F.natDegree_eq i₁] at hm
    rw [hm, Finset.sum_eq_zero (fun i hi => by rw [hno i (Finset.mem_range.1 hi), map_zero,
      zero_mul]), add_zero]
  set l := F.deg - k with hl
  have hl1 : 1 ≤ l := by omega
  have hlle : l ≤ F.deg := by omega
  have hkl : F.deg - l = k := by omega
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hcoef (MvPolynomial.support_eq_empty.1 h))
  have hH := hhom i₁ l b hlle (by rw [hkl]; exact hb)
  have hnEpos : ∀ j, 0 < nE j := fun j => hnpos _
  set γ : Fin s → ℕ := fun j => b (Sum.inr ⟨j, hnEpos j⟩) with hγ
  rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv hnEpos)
    (fun j : {j // 0 < nE j} => b (Sum.inr j) * nE j.1) (fun j => γ j * nE j)
    (fun _ => rfl)] at hH
  have hreal : ∑ j, ((b (Sum.inl j) : ℕ) : ℝ) * (nY j : ℝ) + ∑ j, (γ j : ℝ) * (nE j : ℝ) =
      (l : ℝ) * K := by exact_mod_cast hH
  have hY' : ∀ j, (nY j : ℝ) = K / σq * w j := fun j => by
    have h1 := hωn (Fin.castAdd s j)
    simp only [hωq, Fin.append_left] at h1
    rw [h1]
    simp only [hnY]
    field_simp
  have hE' : ∀ j, (nE j : ℝ) = K / σq * (ε j / t') := fun j => by
    have h1 := hωn (Fin.natAdd a j)
    simp only [hωq, Fin.append_right] at h1
    push_cast at h1
    rw [h1]
    simp only [hnE]
    field_simp
  have e1 : ∑ j, ((b (Sum.inl j) : ℕ) : ℝ) * (nY j : ℝ) =
      (K / σq) * ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hY' j]
    ring
  have e2 : ∑ j, (γ j : ℝ) * (nE j : ℝ) = (K / σq) * ((∑ j, (γ j : ℝ) * (ε j : ℝ)) / t') := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hE' j]
    ring
  rw [e1, e2, ← mul_add] at hreal
  refine ⟨γ, l, fun j => b (Sum.inl j), σq, hl1, hdeg ▸ hlle, hσt, hσ1, ?_⟩
  have hfin : ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) + (∑ j, (γ j : ℝ) * (ε j : ℝ)) / t' =
      (l : ℝ) * σq := by
    calc _ = (σq / K) * ((K / σq) * (∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) +
          (∑ j, (γ j : ℝ) * (ε j : ℝ)) / t')) := by field_simp
      _ = (σq / K) * ((l : ℝ) * K) := by rw [hreal]
      _ = (l : ℝ) * σq := by field_simp
  exact hfin.symm

theorem logTau_eq_point (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    (ε : Fin s → ℚ) (hε : ∀ j, 0 < ε j) (hfin : logTau D e x Y w (fun j => (ε j : ℝ)) ≠ ⊤) :
    ∃ (γ : Fin s → ℕ) (l : ℕ) (b : Fin a → ℕ), γ ≠ 0 ∧ 1 ≤ l ∧ l ≤ logMu D e ∧
      ∑ j, (b j : ℝ) * (w j : ℝ) < l ∧
      (logTau D e x Y w (fun j => (ε j : ℝ))).toReal =
        (∑ j, (γ j : ℝ) * (ε j : ℝ)) / ((l : ℝ) - ∑ j, (b j : ℝ) * (w j : ℝ)) := by
  have hεR : ∀ j, (0 : ℝ) < (ε j : ℝ) := fun j => by exact_mod_cast hε j
  obtain ⟨M, hM⟩ := logOmega_const_mem g hD hL
  obtain ⟨j₀⟩ : Nonempty (Fin s) := by
    by_contra hs
    rw [not_nonempty_iff] at hs
    apply hfin
    have hall : ∀ t : ℝ, 0 < t → t⁻¹ • (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w := by
      intro t _
      have h1 : t⁻¹ • (fun j => (ε j : ℝ)) = fun _ => M := funext fun j => isEmptyElim j
      rw [h1]
      exact hM M le_rfl
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have h1 : ENNReal.ofReal ((r : ℝ) + 1) ≤ logTau D e x Y w (fun j => (ε j : ℝ)) := by
      unfold logTau
      exact le_iSup₂_of_le ((r : ℝ) + 1) (by positivity)
        (le_iSup_of_le (hall _ (by positivity)) le_rfl)
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hpos : logTau D e x Y w (fun j => (ε j : ℝ)) ≠ 0 := by
    set M' := max M 1 with hM'
    have hM'1 : (1 : ℝ) ≤ M' := le_max_right _ _
    set S := ∑ j, 1 / (ε j : ℝ) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => (one_div_pos.2 (hεR j)).le
    set r : ℝ := 1 / (M' * (1 + S)) with hr
    have hr0 : 0 < r := one_div_pos.2 (mul_pos (by linarith) (by linarith))
    have hmem : r⁻¹ • (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w := by
      have hc := hM M' (le_max_left _ _)
      have hδ : ∀ j, 0 ≤ ((r⁻¹ • (fun j => (ε j : ℝ)) - fun _ => M' : Fin s → ℝ)) j := fun j => by
        have h1 : 1 / (ε j : ℝ) ≤ S := Finset.single_le_sum (f := fun j => 1 / (ε j : ℝ))
          (fun k _ => (one_div_pos.2 (hεR k)).le) (Finset.mem_univ j)
        have h2 : 1 ≤ (1 + S) * (ε j : ℝ) := by
          have h3 : 1 / (ε j : ℝ) * (ε j : ℝ) = 1 := one_div_mul_cancel (hεR j).ne'
          nlinarith [hεR j]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr, one_div, inv_inv]
        nlinarith
      have := logOmega_add_nonneg (e := e) (x := x) (Y := Y) (w := w) hc hδ
      convert this using 1
      ext j
      simp
    have h1 : ENNReal.ofReal r ≤ logTau D e x Y w (fun j => (ε j : ℝ)) := by
      unfold logTau
      exact le_iSup₂_of_le r hr0 (le_iSup_of_le hmem le_rfl)
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr0) h1)
  set t := (logTau D e x Y w (fun j => (ε j : ℝ))).toReal with htdef
  have ht : 0 < t := ENNReal.toReal_pos hpos hfin
  have hτt : logTau D e x Y w (fun j => (ε j : ℝ)) = ENNReal.ofReal t :=
    (ENNReal.ofReal_toReal hfin).symm
  have hin : t⁻¹ • (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w := by
    refine (logTau_one_le_iff g hD hL (fun j => ?_)).2 ?_
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.2 ht) (hεR j)
    · rw [logTau_smul _ (inv_pos.2 ht), hτt, ← ENNReal.ofReal_mul (inv_pos.2 ht).le,
        inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
  have hout : ∀ t' : ℝ, t < t' → t'⁻¹ • (fun j => (ε j : ℝ)) ∉ logOmega (e := e) x Y w := by
    intro t' htt hm
    have h1 : ENNReal.ofReal t' ≤ logTau D e x Y w (fun j => (ε j : ℝ)) := by
      unfold logTau
      exact le_iSup₂_of_le t' (lt_trans ht htt) (le_iSup_of_le hm le_rfl)
    rw [hτt] at h1
    have := (ENNReal.ofReal_le_ofReal_iff ht.le).1 h1
    linarith
  obtain ⟨γ, l, b, hγ, hl1, hlμ, hB, heq⟩ := logPoint_limit (μ := logMu D e)
    (fun j => (w j : ℝ)) (fun j => by exact_mod_cast (hL.2.2.1 j).1)
    (fun j => (ε j : ℝ)) hεR ht (fun t' htt _ =>
      logPoint_at g hD hL ε hε j₀ ht hin t' htt (hout t' htt))
  exact ⟨γ, l, b, hγ, hl1, hlμ, hB, heq⟩

private theorem logConcave_cross {c d : ℚ × ℚ} (hcd : c ≠ d) {t : ℝ}
    (h : (c.1 : ℝ) + (c.2 : ℝ) * t = (d.1 : ℝ) + (d.2 : ℝ) * t) :
    t = (((d.1 - c.1) / (c.2 - d.2) : ℚ) : ℝ) := by
  have h2 : c.2 ≠ d.2 := by
    intro h2
    apply hcd
    have h3 : (c.1 : ℝ) = d.1 := by rw [h2] at h; linarith
    exact Prod.ext (by exact_mod_cast h3) h2
  have h2' : (c.2 : ℝ) - d.2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h2)
  push_cast
  rw [eq_div_iff h2']
  linear_combination h

private theorem logConcave_cover (τ : ℝ → ℝ) (hτ : ContinuousOn τ (Set.Icc 0 1))
    (A : Finset (ℚ × ℚ))
    (haff : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∃ c ∈ A, τ t = (c.1 : ℝ) + (c.2 : ℝ) * t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ c ∈ A, τ t = (c.1 : ℝ) + (c.2 : ℝ) * t := by
  by_contra hno
  push Not at hno
  set S : Set ℝ := ⋃ c ∈ A, (Set.Icc (0 : ℝ) 1 ∩
    (fun t => τ t - ((c.1 : ℝ) + (c.2 : ℝ) * t)) ⁻¹' {0}) with hS
  have hSc : IsClosed S := by
    refine isClosed_biUnion_finset fun c _ => ?_
    exact (hτ.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have htS : t ∉ S := by
    simp only [hS, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      not_exists, not_and]
    intro c hc _ h
    exact hno c hc (sub_eq_zero.1 h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl t htS
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ dist (q : ℝ) t < r := by
    rcases lt_or_eq_of_le ht.2 with h1 | h1
    · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min (show t < t + r by linarith) h1)
      have hq'1 := lt_of_lt_of_le hq' (min_le_left _ _)
      have hq'2 := lt_of_lt_of_le hq' (min_le_right _ _)
      refine ⟨q, ⟨by linarith [ht.1], hq'2.le⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    · refine ⟨1, by simp, ?_⟩
      rw [h1]
      simpa using hr
  apply hball hq2
  obtain ⟨c, hc, hceq⟩ := haff q (by exact_mod_cast hq1.1) (by exact_mod_cast hq1.2)
  simp only [hS, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨c, hc, hq1, ?_⟩
  change τ (q : ℝ) - ((c.1 : ℝ) + (c.2 : ℝ) * (q : ℝ)) = 0
  exact sub_eq_zero.mpr hceq

private theorem logConcave_piece (τ : ℝ → ℝ) (hτ : ContinuousOn τ (Set.Icc 0 1))
    (A : Finset (ℚ × ℚ))
    (haff : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∃ c ∈ A, τ t = (c.1 : ℝ) + (c.2 : ℝ) * t)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hE : ∀ t ∈ Set.Ioo u v, ∀ c ∈ A, ∀ d ∈ A,
      (c.1 : ℝ) + (c.2 : ℝ) * t = (d.1 : ℝ) + (d.2 : ℝ) * t → c = d) :
    ∃ c ∈ A, ∀ t ∈ Set.Icc u v, τ t = (c.1 : ℝ) + (c.2 : ℝ) * t := by
  set Z : ℚ × ℚ → Set ℝ := fun c => Set.Icc (0 : ℝ) 1 ∩
    (fun t => τ t - ((c.1 : ℝ) + (c.2 : ℝ) * t)) ⁻¹' {0} with hZ
  have hZc : ∀ c, IsClosed (Z c) := fun c =>
    (hτ.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hmemZ : ∀ c t, t ∈ Z c ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ τ t = (c.1 : ℝ) + (c.2 : ℝ) * t := by
    intro c t
    simp only [hZ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
  have hsub : Set.Ioo u v ⊆ Set.Icc 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmid : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  obtain ⟨c₀, hc₀, hc₀eq⟩ := logConcave_cover τ hτ A haff (hsub hmid)
  have hIoo : Set.Ioo u v ⊆ Z c₀ := by
    by_contra hno
    obtain ⟨t0, ht0, ht0n⟩ := Set.not_subset.1 hno
    have hcov : Set.Ioo u v ⊆ Z c₀ ∪ ⋃ c ∈ A.erase c₀, Z c := by
      intro t ht
      obtain ⟨c, hc, hceq⟩ := logConcave_cover τ hτ A haff (hsub ht)
      by_cases h : c = c₀
      · left
        subst h
        exact (hmemZ _ _).2 ⟨hsub ht, hceq⟩
      · right
        exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hc⟩))
          ((hmemZ _ _).2 ⟨hsub ht, hceq⟩)
    obtain ⟨t, ht, ht1, ht2⟩ := (isPreconnected_closed_iff.1 isPreconnected_Ioo) (Z c₀)
      (⋃ c ∈ A.erase c₀, Z c) (hZc c₀) (isClosed_biUnion_finset fun c _ => hZc c) hcov
      ⟨(u + v) / 2, hmid, (hmemZ _ _).2 ⟨hsub hmid, hc₀eq⟩⟩
      ⟨t0, ht0, (hcov ht0).resolve_left ht0n⟩
    obtain ⟨c, hc, htc⟩ := Set.mem_iUnion₂.1 ht2
    have h1 := ((hmemZ _ _).1 ht1).2
    have h2 := ((hmemZ _ _).1 htc).2
    exact (Finset.mem_erase.1 hc).1
      (hE t ht c (Finset.mem_of_mem_erase hc) c₀ hc₀ (h2.symm.trans h1))
  refine ⟨c₀, hc₀, fun t ht => ?_⟩
  have hcl : Set.Icc u v ⊆ Z c₀ := by
    rw [← closure_Ioo huv.ne]
    exact (hZc c₀).closure_subset_iff.2 hIoo
  exact ((hmemZ _ _).1 (hcl ht)).2

private theorem logConcave_eventually (A : Finset (ℚ × ℚ)) (p : ℝ) :
    ∀ᶠ t in nhdsWithin p {p}ᶜ, ∀ c ∈ A, ∀ d ∈ A,
      (c.1 : ℝ) + (c.2 : ℝ) * t = (d.1 : ℝ) + (d.2 : ℝ) * t → c = d := by
  have hall : ∀ cd ∈ A ×ˢ A, ∀ᶠ t in nhdsWithin p {p}ᶜ,
      ((cd.1.1 : ℝ) + (cd.1.2 : ℝ) * t = (cd.2.1 : ℝ) + (cd.2.2 : ℝ) * t → cd.1 = cd.2) := by
    intro cd _
    by_cases h : cd.1 = cd.2
    · exact Filter.Eventually.of_forall fun _ _ => h
    · set r : ℝ := (((cd.2.1 - cd.1.1) / (cd.1.2 - cd.2.2) : ℚ) : ℝ) with hr
      have hev : ∀ᶠ t in nhdsWithin p {p}ᶜ, t ≠ r := by
        by_cases hrp : r = p
        · rw [hrp]
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact ht
        · exact (eventually_ne_nhds (Ne.symm hrp)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev] with t ht heq
      exact absurd (logConcave_cross h heq) ht
  have h2 := (Filter.eventually_all_finset (A ×ˢ A)).2 hall
  filter_upwards [h2] with t ht c hc d hd heq
  exact ht (c, d) (Finset.mem_product.2 ⟨hc, hd⟩) heq

private theorem logConcave_chord (τ : ℝ → ℝ) (hτ : ContinuousOn τ (Set.Icc 0 1))
    (A : Finset (ℚ × ℚ))
    (haff : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∃ c ∈ A, τ t = (c.1 : ℝ) + (c.2 : ℝ) * t)
    (hslope : ∀ t : ℚ, 0 < t → t < 1 → ∃ dr dl : ℝ, HasDerivWithinAt τ dr (Set.Ici (t : ℝ)) t ∧
      HasDerivWithinAt τ dl (Set.Iic (t : ℝ)) t ∧ dr ≤ dl)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∀ t ∈ Set.Icc x y, τ x + (τ y - τ x) / (y - x) * (t - x) ≤ τ t := by
  set sl := (τ y - τ x) / (y - x) with hsl
  set G : ℝ → ℝ := fun t => τ t - (τ x + sl * (t - x)) with hG
  have hsub : Set.Icc x y ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hx hy
  have hGc : ContinuousOn G (Set.Icc x y) :=
    (hτ.mono hsub).sub (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)))
  have hGx : G x = 0 := by simp [hG]
  have hGy : G y = 0 := by
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
    simp only [hG, hsl]
    field_simp
    ring
  by_contra hneg
  push Not at hneg
  obtain ⟨t₀, ht₀, hlt⟩ := hneg
  have hG0 : G t₀ < 0 := by simp only [hG]; linarith
  obtain ⟨m₀, hm₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t₀, ht₀⟩ hGc
  have hmin' : ∀ t ∈ Set.Icc x y, G m₀ ≤ G t := fun t ht => isMinOn_iff.1 hmin t ht
  set M : Set ℝ := Set.Icc x y ∩ G ⁻¹' Set.Iic (G m₀) with hM
  have hMc : IsClosed M := hGc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hMne : M.Nonempty := ⟨m₀, hm₀, le_refl (G m₀)⟩
  have hMb : BddAbove M := ⟨y, fun t ht => ht.1.2⟩
  set ms := sSup M with hms_def
  have hms : ms ∈ M := hMc.csSup_mem hMne hMb
  have hGm0 : G m₀ < 0 := lt_of_le_of_lt (hmin' t₀ ht₀) hG0
  have hGm : G ms = G m₀ := le_antisymm hms.2 (hmin' ms hms.1)
  have hxms : x < ms := lt_of_le_of_ne hms.1.1 (fun h => by rw [← h] at hGm; linarith)
  have hmsy : ms < y := lt_of_le_of_ne hms.1.2 (fun h => by rw [h] at hGm; linarith)
  have hev := logConcave_eventually A ms

  obtain ⟨u₁, hu₁, hsub₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hev.filter_mono (nhdsWithin_mono ms (s := Set.Ioi ms) (t := {ms}ᶜ) fun t ht => show t ≠ ms from ne_of_gt ht))
  set v := min u₁ y with hv
  have hmsv : ms < v := lt_min hu₁ hmsy
  obtain ⟨c, hc, hcτ⟩ := logConcave_piece τ hτ A haff (by linarith) hmsv
    (le_trans (min_le_right _ _) hy)
    (fun t ht => hsub₁ ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)

  obtain ⟨l₁, hl₁, hsub₂⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (hev.filter_mono (nhdsWithin_mono ms (s := Set.Iio ms) (t := {ms}ᶜ) fun t ht => show t ≠ ms from ne_of_lt ht))
  set l := max l₁ x with hl
  have hlms : l < ms := max_lt hl₁ hxms
  obtain ⟨c', hc', hc'τ⟩ := logConcave_piece τ hτ A haff (le_trans hx (le_max_right _ _)) hlms
    (by linarith)
    (fun t ht => hsub₂ ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩)

  have hvM : v ∉ M := fun h => absurd (le_csSup hMb h) (not_le.2 hmsv)
  have hvI : v ∈ Set.Icc x y := ⟨by linarith, min_le_right _ _⟩
  have hGv : G m₀ < G v := by
    by_contra h
    exact hvM ⟨hvI, not_lt.1 h⟩
  have hτv := hcτ v ⟨hmsv.le, le_rfl⟩
  have hτms := hcτ ms ⟨le_rfl, hmsv.le⟩
  have hcsl : sl < (c.2 : ℝ) := by
    have e : G v - G ms = ((c.2 : ℝ) - sl) * (v - ms) := by
      simp only [hG]
      rw [hτv, hτms]
      ring
    have hpos : 0 < ((c.2 : ℝ) - sl) * (v - ms) := by rw [← e]; linarith
    have := (mul_pos_iff_of_pos_right (sub_pos.2 hmsv)).1 hpos
    linarith
  have hlI : l ∈ Set.Icc x y := ⟨le_max_right _ _, by linarith⟩
  have hτl := hc'τ l ⟨le_rfl, hlms.le⟩
  have hτms' := hc'τ ms ⟨hlms.le, le_rfl⟩
  have hc'sl : (c'.2 : ℝ) ≤ sl := by
    have e : G l - G ms = -(((c'.2 : ℝ) - sl) * (ms - l)) := by
      simp only [hG]
      rw [hτl, hτms']
      ring
    have h1 : G ms ≤ G l := by rw [hGm]; exact hmin' l hlI
    by_contra h
    push Not at h
    have : 0 < ((c'.2 : ℝ) - sl) * (ms - l) := mul_pos (by linarith) (by linarith)
    linarith
  by_cases hcc : c = c'
  · subst hcc
    linarith
  · have hcross : (c.1 : ℝ) + (c.2 : ℝ) * ms = (c'.1 : ℝ) + (c'.2 : ℝ) * ms := by
      rw [← hτms, ← hτms']
    have hq := logConcave_cross hcc hcross
    set q : ℚ := (c'.1 - c.1) / (c.2 - c'.2) with hqdef
    have hq0 : (0 : ℚ) < q := by
      have : (0 : ℝ) < q := by rw [← hq]; linarith
      exact_mod_cast this
    have hq1 : q < 1 := by
      have : (q : ℝ) < 1 := by rw [← hq]; linarith
      exact_mod_cast this
    obtain ⟨dr, dl, hdr, hdl, hdrl⟩ := hslope q hq0 hq1
    rw [← hq] at hdr hdl
    have haffd : ∀ k₁ k₂ : ℝ, HasDerivAt (fun t : ℝ => k₁ + k₂ * t) k₂ ms := by
      intro k₁ k₂
      simpa using ((hasDerivAt_id ms).const_mul k₂).const_add k₁
    have hdr' : HasDerivWithinAt τ (c.2 : ℝ) (Set.Ici ms) ms := by
      refine (haffd (c.1 : ℝ) (c.2 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ hτms
      filter_upwards [Icc_mem_nhdsGE hmsv] with t ht
      exact hcτ t ht
    have hdl' : HasDerivWithinAt τ (c'.2 : ℝ) (Set.Iic ms) ms := by
      refine (haffd (c'.1 : ℝ) (c'.2 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ hτms'
      filter_upwards [Icc_mem_nhdsLE hlms] with t ht
      exact hc'τ t ht
    have e1 : dr = (c.2 : ℝ) := (uniqueDiffWithinAt_Ici ms).eq_deriv _ hdr hdr'
    have e2 : dl = (c'.2 : ℝ) := (uniqueDiffWithinAt_Iic ms).eq_deriv _ hdl hdl'
    rw [e1, e2] at hdrl
    linarith

private theorem logSlope_unique {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    [IsDomain (logConeBase x Y e N nY nE)]
    {F F' : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) (hF' : IsLogConeSystem x Y e N nY nE F') :
    F.deg = F'.deg ∧ ∀ i, F.f i = F'.f i := by
  refine ⟨hF.deg_eq.trans hF'.deg_eq.symm, fun i => ?_⟩
  have hinj : Function.Injective (algebraMap
      (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))) :=
    IsFractionRing.injective _ _
  exact Polynomial.map_injective _ hinj (by rw [hF.map_eq i, hF'.map_eq i])

private theorem logSlope_hom {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (hpos : ∀ j, 0 < nE j)
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) (i : Fin m) (l : ℕ) (b : LogConeVar a nE →₀ ℕ)
    (hl : l ≤ F.deg) (hb : b ∈ ((F.f i).coeff (F.deg - l)).support) :
    ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) +
      ∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * ((nE j : ℝ) / N) = l := by
  obtain ⟨F', hF', -, hhom, -⟩ := logCone_exists_system hS.toIsLogConeData
  obtain ⟨hdeg, hf⟩ := logSlope_unique hF hF'
  rw [hdeg, hf i] at hb
  have hH := hhom i l b (hdeg ▸ hl) hb
  rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv hpos)
    (fun j : {j // 0 < nE j} => b (Sum.inr j) * nE j.1)
    (fun j => b (Sum.inr ⟨j, hpos j⟩) * nE j) (fun _ => rfl)] at hH
  have hreal : ∑ j, (b (Sum.inl j) : ℝ) * (nY j : ℝ) + ∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * (nE j : ℝ) =
      (l : ℝ) * N := by exact_mod_cast hH
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hw : ∀ j, (w j : ℝ) = (nY j : ℝ) / N := fun j => by
    rw [hS.w_eq j]; push_cast; rfl
  simp_rw [hw]
  have e1 : ∑ j, (b (Sum.inl j) : ℝ) * ((nY j : ℝ) / N) +
      ∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * ((nE j : ℝ) / N) =
      (∑ j, (b (Sum.inl j) : ℝ) * (nY j : ℝ) + ∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * (nE j : ℝ)) / N := by
    rw [add_div, Finset.sum_div, Finset.sum_div]
    simp_rw [mul_div_assoc]
  rw [e1, hreal]
  field_simp

private theorem logSlope_move {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (hpos : ∀ j, 0 < nE j)
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) :
    ∃ h : ℝ, 0 < h ∧ ∀ ε' : Fin s → ℝ, (∀ j, 0 < ε' j) →
      (∀ j, (1 - h) * ((nE j : ℝ) / N) ≤ ε' j) →
      (∀ q ∈ logConePoints (e := e) x Y w N nY nE F, 1 ≤ ∑ j, q j * ε' j) →
      ε' ∈ logOmega (e := e) x Y w := by
  obtain ⟨h, hh, hmove⟩ := logCompare_move g hS
  refine ⟨h, hh, fun ε' hε' hle hΓ => hmove ε' (fun j => (hε' j).le) hle (fun j _ => hε' j) F hF
    (fun i l hl1 hlμ => ?_)⟩
  set P := (F.f i).coeff (F.deg - l) with hP
  rw [MvPolynomial.as_sum P]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hhom := logSlope_hom g hS hpos F hF i l b hlμ hb
  set γ : Fin s → ℕ := fun j => b (Sum.inr ⟨j, hpos j⟩) with hγ
  have hterm : MvPolynomial.monomial b (MvPolynomial.coeff b P) =
      MvPolynomial.coeff b P • (MvPolynomial.C (∏ j ∈ Finset.univ.filter (fun j => nE j = 0),
        Ideal.Quotient.mk _ (e j) ^ γ j) *
      (∏ j, MvPolynomial.X (Sum.inl j) ^ b (Sum.inl j)) *
      ∏ j : {j : Fin s // 0 < nE j}, MvPolynomial.X (Sum.inr j) ^ γ j.1) := by
    have hempty : Finset.univ.filter (fun j => nE j = 0) = ∅ := by
      ext j; simp [(hpos j).ne']
    rw [hempty, Finset.prod_empty, map_one, one_mul, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type]
  rw [hterm]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => b (Sum.inl j), γ, ?_, ?_, rfl⟩)
  · exact hhom
  · by_cases hγ0 : γ = 0
    · have h0 : ∀ j, (γ j : ℝ) = 0 := fun j => by simp [hγ0]
      have h1 : ∑ j, (γ j : ℝ) * ε' j = 0 := Finset.sum_eq_zero fun j _ => by rw [h0 j, zero_mul]
      have h2 : ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [h0 j, zero_mul]
      have hh' : ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) = l := hhom
      rw [h2] at hh'
      rw [h1]
      linarith
    · obtain ⟨j₁, hj₁⟩ : ∃ j, γ j ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hγ0 (funext hno)
      have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
      have hGpos : 0 < ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (γ j : ℝ) * ((nE j : ℝ) / N))
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hN.le))
          (Finset.mem_univ j₁))
        exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj₁)
          (div_pos (by exact_mod_cast hpos j₁) hN)
      have hh' : ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) = l := hhom
      have hB : ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) < l := by linarith
      have hq : (fun j => if h : 0 < nE j then (b (Sum.inr ⟨j, h⟩) : ℝ) /
          ((l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ)) else 0) ∈
          logConePoints (e := e) x Y w N nY nE F :=
        ⟨i, l, b, hl1, hlμ, hb, ⟨⟨j₁, hpos j₁⟩, hj₁⟩, hB, fun j => rfl⟩
      have h1 := hΓ _ hq
      have hLB : 0 < (l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ) := by linarith
      have h2 : ∑ j, (if h : 0 < nE j then (b (Sum.inr ⟨j, h⟩) : ℝ) /
          ((l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ)) else 0) * ε' j =
          (∑ j, (γ j : ℝ) * ε' j) / ((l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (hpos j)]
        ring
      rw [h2, le_div_iff₀ hLB] at h1
      linarith

private theorem logSlope_lower {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (hpos : ∀ j, 0 < nE j)
    (hτ : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1)
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F)
    (hone : ∀ q ∈ logConePoints (e := e) x Y w N nY nE F, ∑ j, q j * ((nE j : ℝ) / N) = 1)
    (δ : Fin s → ℝ) (d : ℝ)
    (hd : ∀ q ∈ logConePoints (e := e) x Y w N nY nE F, d ≤ ∑ j, q j * δ j) :
    ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      1 + t * d ≤ (logTau D e x Y w (fun j => (nE j : ℝ) / N + t * δ j)).toReal := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hε₂ : ∀ j, (0 : ℝ) < (nE j : ℝ) / N := fun j => div_pos (by exact_mod_cast hpos j) hN
  obtain ⟨h, hh, hmove⟩ := logSlope_move g hS hpos F hF
  have hfinτ := (logTau_continuousOn g hS.germ hS.lift hε₂
    (by rw [hτ]; exact ENNReal.one_ne_top)).1
  have hc1 : Filter.Tendsto (fun t : ℝ => 1 + t * d) (nhds 0) (nhds 1) := by
    have : Filter.Tendsto (fun t : ℝ => 1 + t * d) (nhds 0) (nhds (1 + 0 * d)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    simpa using this
  have hc2 : ∀ j, Filter.Tendsto (fun t : ℝ => (nE j : ℝ) / N + t * δ j) (nhds 0)
      (nhds ((nE j : ℝ) / N)) := fun j => by
    have : Filter.Tendsto (fun t : ℝ => (nE j : ℝ) / N + t * δ j) (nhds 0)
        (nhds ((nE j : ℝ) / N + 0 * δ j)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    simpa using this
  have hc3 : ∀ j, Filter.Tendsto (fun t : ℝ => ((nE j : ℝ) / N + t * δ j) / (1 + t * d)) (nhds 0)
      (nhds ((nE j : ℝ) / N)) := fun j => by
    have h := (hc2 j).div hc1 one_ne_zero
    rwa [div_one] at h
  have e1 : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + t * d := hc1.eventually (lt_mem_nhds one_pos)
  have e2 : ∀ᶠ t in nhds (0 : ℝ), ∀ j, 0 < (nE j : ℝ) / N + t * δ j :=
    Filter.eventually_all.2 fun j => (hc2 j).eventually (lt_mem_nhds (hε₂ j))
  have e3 : ∀ᶠ t in nhds (0 : ℝ), ∀ j,
      (1 - h) * ((nE j : ℝ) / N) < ((nE j : ℝ) / N + t * δ j) / (1 + t * d) :=
    Filter.eventually_all.2 fun j => (hc3 j).eventually (lt_mem_nhds (by nlinarith [mul_pos hh (hε₂ j)]))
  filter_upwards [(e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht3 (ht : 0 < t)
  obtain ⟨h1, h2, h3⟩ := ht3
  set c := 1 + t * d with hc
  set P : Fin s → ℝ := fun j => (nE j : ℝ) / N + t * δ j with hP
  have hPpos : ∀ j, 0 < P j := h2
  have hQpos : ∀ j, 0 < (c⁻¹ • P) j := fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 h1) (hPpos j)
  have hmem : c⁻¹ • P ∈ logOmega (e := e) x Y w := by
    refine hmove (c⁻¹ • P) hQpos (fun j => ?_) (fun q hq => ?_)
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_eq_div]
      exact (h3 j).le
    · have hqP : ∑ j, q j * P j = 1 + t * ∑ j, q j * δ j := by
        simp only [hP, mul_add, Finset.sum_add_distrib]
        rw [hone q hq, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      have h4 : ∑ j, q j * (c⁻¹ • P) j = c⁻¹ * ∑ j, q j * P j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h4, hqP, inv_mul_eq_div, le_div_iff₀ h1, one_mul]
      have := hd q hq
      nlinarith
  have hτ1 := (logTau_one_le_iff g hS.germ hS.lift hQpos).1 hmem
  have hPeq : P = c • (c⁻¹ • P) := by rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  have hle : ENNReal.ofReal c ≤ logTau D e x Y w P := by
    rw [hPeq, logTau_smul _ h1]
    calc ENNReal.ofReal c = ENNReal.ofReal c * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  have := ENNReal.toReal_mono (hfinτ P hPpos) hle
  rwa [ENNReal.toReal_ofReal h1.le] at this

private theorem logSlope_upper {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (hpos : ∀ j, 0 < nE j)
    (hτ : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1)
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F)
    (hone : ∀ q ∈ logConePoints (e := e) x Y w N nY nE F, ∑ j, q j * ((nE j : ℝ) / N) = 1)
    (δ : Fin s → ℝ) (q₀ : Fin s → ℝ) (hq₀ : q₀ ∈ logConePoints (e := e) x Y w N nY nE F)
    {c : ℝ} (hc : ∑ j, q₀ j * δ j < c) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ s' ∈ Set.Ioo 0 t₀,
      (logTau D e x Y w (fun j => (nE j : ℝ) / N + s' * δ j)).toReal ≤ 1 + s' * c := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hε₂ : ∀ j, (0 : ℝ) < (nE j : ℝ) / N := fun j => div_pos (by exact_mod_cast hpos j) hN
  have hfinτ := (logTau_continuousOn g hS.germ hS.lift hε₂
    (by rw [hτ]; exact ENNReal.one_ne_top)).1
  set δ' : Fin s → ℝ := fun j => δ j - c * ((nE j : ℝ) / N) with hδ'
  have hc1 : Filter.Tendsto (fun t : ℝ => 1 - t * c) (nhds 0) (nhds 1) := by
    have : Filter.Tendsto (fun t : ℝ => 1 - t * c) (nhds 0) (nhds (1 - 0 * c)) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0
    simpa using this
  have hc2 : Filter.Tendsto (fun t : ℝ => t / (1 - t * c)) (nhds 0) (nhds 0) := by
    have h : Filter.Tendsto (fun t : ℝ => t / (1 - t * c)) (nhds 0) (nhds (0 / 1)) :=
      Filter.tendsto_id.div hc1 one_ne_zero
    rwa [zero_div] at h
  have hc3 : ∀ j, Filter.Tendsto (fun t : ℝ => (nE j : ℝ) / N + t * δ' j) (nhds 0)
      (nhds ((nE j : ℝ) / N)) := fun j => by
    have : Filter.Tendsto (fun t : ℝ => (nE j : ℝ) / N + t * δ' j) (nhds 0)
        (nhds ((nE j : ℝ) / N + 0 * δ' j)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    simpa using this
  have ev : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 - t * c ∧ t / (1 - t * c) < t₀ ∧
      ∀ j, 0 < (nE j : ℝ) / N + t * δ' j :=
    (hc1.eventually (lt_mem_nhds one_pos)).and ((hc2.eventually (gt_mem_nhds ht₀)).and
      (Filter.eventually_all.2 fun j => (hc3 j).eventually (lt_mem_nhds (hε₂ j))))
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff.1 ev
  set r := r0 / 2 with hr
  have hrpos : 0 < r := by positivity
  have hgood : ∀ t ∈ Set.Icc 0 r, 0 < 1 - t * c ∧ t / (1 - t * c) < t₀ ∧
      ∀ j, 0 < (nE j : ℝ) / N + t * δ' j := fun t ht => hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2])
  have hq₀' := hq₀
  obtain ⟨i, l, b, hl1, hlμ, hb, -, hB, hq⟩ := hq₀'
  have hh := logSlope_hom g hS hpos F hF i l b hlμ hb
  set B := ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) with hBdef
  have hLB : 0 < (l : ℝ) - B := by linarith
  have hγq : ∀ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) = ((l : ℝ) - B) * q₀ j := fun j => by
    rw [hq j, dif_pos (hpos j)]
    field_simp
  have hfail : ¬ ∀ t : ℝ, 0 ≤ t → t ≤ r →
      (fun j => (nE j : ℝ) / N + t * δ' j) ∈ logOmega (e := e) x Y w := by
    intro hseg
    have h1 := logCompare_segment g hS hpos δ' hrpos hseg F hF i l hl1 hlμ b hb
    rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv hpos)
      (fun j : {j // 0 < nE j} => (b (Sum.inr j) : ℝ) * ((nE j.1 : ℝ) / N + r * δ' j.1))
      (fun j => (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * ((nE j : ℝ) / N + r * δ' j)) (fun _ => rfl)] at h1
    have e1 : ∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * ((nE j : ℝ) / N + r * δ' j) =
        ∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * ((nE j : ℝ) / N) +
          r * (((l : ℝ) - B) * (∑ j, q₀ j * δ j - c)) := by
      have e2 : ∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * δ' j =
          ((l : ℝ) - B) * (∑ j, q₀ j * δ j - c) := by
        have h3 := hone q₀ hq₀
        calc ∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * δ' j
            = ∑ j, (((l : ℝ) - B) * q₀ j) * (δ j - c * ((nE j : ℝ) / N)) :=
              Finset.sum_congr rfl fun j _ => by rw [hγq j]
          _ = ((l : ℝ) - B) * (∑ j, q₀ j * δ j) -
              ((l : ℝ) - B) * c * ∑ j, q₀ j * ((nE j : ℝ) / N) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = ((l : ℝ) - B) * (∑ j, q₀ j * δ j - c) := by rw [h3]; ring
      rw [← e2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1] at h1
    have h4 : r * (((l : ℝ) - B) * (∑ j, q₀ j * δ j - c)) < 0 :=
      mul_neg_of_pos_of_neg hrpos (mul_neg_of_pos_of_neg hLB (by linarith))
    linarith
  push Not at hfail
  obtain ⟨t, ht0, htr, hnot⟩ := hfail
  obtain ⟨g1, g2, g3⟩ := hgood t ⟨ht0, htr⟩
  have hε₂mem : (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x Y w :=
    (logTau_one_le_iff g hS.germ hS.lift hε₂).2 (le_of_eq hτ.symm)
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hnot
      convert hε₂mem using 1
      funext j
      rw [← h]
      ring
  set s' := t / (1 - t * c) with hs'
  have hs'pos : 0 < s' := div_pos htpos g1
  refine ⟨s', ⟨hs'pos, g2⟩, ?_⟩
  have hlt : logTau D e x Y w (fun j => (nE j : ℝ) / N + t * δ' j) < 1 := by
    by_contra hge
    exact hnot ((logTau_one_le_iff g hS.germ hS.lift g3).2 (not_lt.1 hge))
  have hQpos : ∀ j, 0 < (nE j : ℝ) / N + s' * δ j := fun j => by
    have h1 := g3 j
    have e : (nE j : ℝ) / N + t * δ' j = (1 - t * c) * ((nE j : ℝ) / N + s' * δ j) := by
      rw [hs', hδ']
      field_simp
      ring
    rw [e] at h1
    exact (mul_pos_iff_of_pos_left g1).1 h1
  have heq : (fun j => (nE j : ℝ) / N + t * δ' j) =
      (1 - t * c) • (fun j => (nE j : ℝ) / N + s' * δ j) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hs', hδ']
    field_simp
    ring
  rw [heq, logTau_smul _ g1] at hlt
  have h5 := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal g1.le, ENNReal.toReal_one] at h5
  have h6 : (1 - t * c) * (1 + s' * c) = 1 := by
    rw [hs']
    field_simp
    ring
  have h7 : (1 - t * c) * (logTau D e x Y w (fun j => (nE j : ℝ) / N + s' * δ j)).toReal <
      (1 - t * c) * (1 + s' * c) := by rw [h6]; exact h5
  exact (lt_of_mul_lt_mul_left h7 g1.le).le

private theorem logSlope_affine {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (hpos : ∀ j, 0 < nE j)
    (hτ : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1) (δ : Fin s → ℚ) :
    ∃ t₃ : ℝ, 0 < t₃ ∧ ∃ k : ℝ, ∀ t ∈ Set.Icc 0 t₃,
      (logTau D e x Y w (fun j => (nE j : ℝ) / N + t * (δ j : ℝ))).toReal = 1 + k * t := by
  have hD := hS.germ
  have hL := hS.lift
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hε₂ : ∀ j, (0 : ℝ) < (nE j : ℝ) / N := fun j => div_pos (by exact_mod_cast hpos j) hN
  have hcont := logTau_continuousOn g hD hL hε₂ (by rw [hτ]; exact ENNReal.one_ne_top)
  have hw : ∀ j, (0 : ℝ) < (w j : ℝ) := fun j => by exact_mod_cast (hL.2.2.1 j).1
  have ev : ∀ᶠ t in nhds (0 : ℝ), ∀ j, (nE j : ℝ) / N / 2 < (nE j : ℝ) / N + t * (δ j : ℝ) ∧
      (nE j : ℝ) / N + t * (δ j : ℝ) < 2 * ((nE j : ℝ) / N) := by
    refine Filter.eventually_all.2 fun j => ?_
    have hc : Filter.Tendsto (fun t : ℝ => (nE j : ℝ) / N + t * (δ j : ℝ)) (nhds 0)
        (nhds ((nE j : ℝ) / N)) := by
      have : Filter.Tendsto (fun t : ℝ => (nE j : ℝ) / N + t * (δ j : ℝ)) (nhds 0)
          (nhds ((nE j : ℝ) / N + 0 * (δ j : ℝ))) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this
    exact (hc.eventually (lt_mem_nhds (by linarith [hε₂ j]))).and
      (hc.eventually (gt_mem_nhds (by linarith [hε₂ j])))
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨t₂, ht₂0, ht₂r⟩ := exists_rat_btwn hr0
  have ht₂0' : (0 : ℚ) < t₂ := by exact_mod_cast ht₂0
  have hgood : ∀ t ∈ Set.Icc (0 : ℝ) t₂, ∀ j,
      (nE j : ℝ) / N / 2 < (nE j : ℝ) / N + t * (δ j : ℝ) ∧
        (nE j : ℝ) / N + t * (δ j : ℝ) < 2 * ((nE j : ℝ) / N) := fun t ht => hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2])
  have hPpos : ∀ t ∈ Set.Icc (0 : ℝ) t₂, ∀ j, 0 < (nE j : ℝ) / N + t * (δ j : ℝ) :=
    fun t ht j => lt_trans (by linarith [hε₂ j]) (hgood t ht j).1
  have hφ2 : ∀ t ∈ Set.Icc (0 : ℝ) t₂,
      (logTau D e x Y w (fun j => (nE j : ℝ) / N + t * (δ j : ℝ))).toReal ≤ 2 := by
    intro t ht
    have h1 : logTau D e x Y w (fun j => (nE j : ℝ) / N + t * (δ j : ℝ)) ≤ ENNReal.ofReal 2 := by
      have h2 := logTau_mono (D := D) (e := e) (x := x) (Y := Y) (w := w)
        (ε := fun j => (nE j : ℝ) / N + t * (δ j : ℝ)) (ε' := (2 : ℝ) • fun j => (nE j : ℝ) / N)
        (fun j => by simp only [Pi.smul_apply, smul_eq_mul]; exact (hgood t ht j).2.le)
      rwa [logTau_smul _ two_pos, hτ, mul_one] at h2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h3
  set μ := logMu D e with hμ
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ j, (μ : ℝ) / (w j : ℝ) + ∑ j, 4 * (μ : ℝ) / ((nE j : ℝ) / N))
  have hKw : ∀ j, (μ : ℝ) / (w j : ℝ) < K := fun j => by
    have h1 : (μ : ℝ) / (w j : ℝ) ≤ ∑ j, (μ : ℝ) / (w j : ℝ) :=
      Finset.single_le_sum (f := fun j => (μ : ℝ) / (w j : ℝ))
        (fun k _ => div_nonneg (Nat.cast_nonneg _) (hw k).le) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, 4 * (μ : ℝ) / ((nE j : ℝ) / N) :=
      Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hε₂ k).le
    linarith
  have hKe : ∀ j, 4 * (μ : ℝ) / ((nE j : ℝ) / N) < K := fun j => by
    have h1 : 4 * (μ : ℝ) / ((nE j : ℝ) / N) ≤ ∑ j, 4 * (μ : ℝ) / ((nE j : ℝ) / N) :=
      Finset.single_le_sum (f := fun j => 4 * (μ : ℝ) / ((nE j : ℝ) / N))
        (fun k _ => div_nonneg (by positivity) (hε₂ k).le) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, (μ : ℝ) / (w j : ℝ) :=
      Finset.sum_nonneg fun k _ => div_nonneg (Nat.cast_nonneg _) (hw k).le
    linarith
  let T := (Fin s → Fin K) × Fin (μ + 1) × (Fin a → Fin K)
  let pair : T → ℚ × ℚ := fun τr =>
    ((∑ j, ((τr.1 j : ℕ) : ℚ) * ((nE j : ℚ) / N)) /
        (((τr.2.1 : ℕ) : ℚ) - ∑ j, ((τr.2.2 j : ℕ) : ℚ) * w j),
      t₂ * (∑ j, ((τr.1 j : ℕ) : ℚ) * δ j) /
        (((τr.2.1 : ℕ) : ℚ) - ∑ j, ((τr.2.2 j : ℕ) : ℚ) * w j))
  let A : Finset (ℚ × ℚ) := Finset.univ.image pair
  let ψ : ℝ → ℝ := fun s' =>
    (logTau D e x Y w (fun j => (nE j : ℝ) / N + ((t₂ : ℝ) * s') * (δ j : ℝ))).toReal
  have hψc : ContinuousOn ψ (Set.Icc 0 1) := by
    have hf : Continuous (fun s' : ℝ => fun j => (nE j : ℝ) / N + ((t₂ : ℝ) * s') * (δ j : ℝ)) :=
      continuous_pi fun j => continuous_const.add
        ((continuous_const.mul continuous_id).mul continuous_const)
    refine hcont.2.comp hf.continuousOn fun s' hs' => ?_
    have ht : (t₂ : ℝ) * s' ∈ Set.Icc (0 : ℝ) t₂ :=
      ⟨mul_nonneg ht₂0.le hs'.1, by nlinarith [hs'.2, hs'.1]⟩
    exact hPpos _ ht
  have haff : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∃ c ∈ A, ψ q = (c.1 : ℝ) + (c.2 : ℝ) * q := by
    intro q hq0 hq1
    have htq : ((t₂ * q : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) t₂ := by
      push_cast
      refine ⟨mul_nonneg ht₂0.le (by exact_mod_cast hq0), ?_⟩
      have : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
      nlinarith
    set εq : Fin s → ℚ := fun j => (nE j : ℚ) / N + (t₂ * q) * δ j with hεqdef
    have hcast : (fun j => (εq j : ℝ)) =
        fun j => (nE j : ℝ) / N + ((t₂ : ℝ) * q) * (δ j : ℝ) := by
      funext j
      simp only [hεqdef]
      push_cast
      ring
    have hεq : ∀ j, 0 < εq j := fun j => by
      have h1 := hPpos _ htq j
      have h2 : ((εq j : ℚ) : ℝ) = (nE j : ℝ) / N + ((t₂ * q : ℚ) : ℝ) * (δ j : ℝ) := by
        simp only [hεqdef]; push_cast; ring
      exact_mod_cast (h2 ▸ h1 : (0 : ℝ) < (εq j : ℝ))
    have hfin : logTau D e x Y w (fun j => (εq j : ℝ)) ≠ ⊤ := by
      rw [hcast]
      refine hcont.1 _ fun j => ?_
      have := hPpos _ htq j
      push_cast at this
      exact this
    obtain ⟨γ, l, b, -, hl1, hlμ, hB, heq⟩ := logTau_eq_point g hD hL εq hεq hfin
    rw [hcast] at heq
    have hψq : ψ q = (logTau D e x Y w
        (fun j => (nE j : ℝ) / N + ((t₂ : ℝ) * q) * (δ j : ℝ))).toReal := rfl
    set B := ∑ j, (b j : ℝ) * (w j : ℝ) with hBdef
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j).le
    have hl0 : (0 : ℝ) < (l : ℝ) - B := by linarith
    have hlμ' : (l : ℝ) ≤ μ := by exact_mod_cast hlμ
    have hG2 : (∑ j, (γ j : ℝ) * (εq j : ℝ)) ≤ 2 * μ := by
      have h1 := hφ2 _ htq
      push_cast at h1
      rw [← hψq, hψq, heq, div_le_iff₀ hl0] at h1
      nlinarith
    have hγK : ∀ j, γ j < K := fun j => by
      have h1 : (γ j : ℝ) * (εq j : ℝ) ≤ ∑ j, (γ j : ℝ) * (εq j : ℝ) :=
        Finset.single_le_sum (f := fun j => (γ j : ℝ) * (εq j : ℝ))
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (hεq k).le))
          (Finset.mem_univ j)
      have h2 : (nE j : ℝ) / N / 2 < (εq j : ℝ) := by
        have := (hgood _ htq j).1
        rw [congrFun hcast j]
        push_cast at this
        exact this
      have h3 : (γ j : ℝ) * ((nE j : ℝ) / N) ≤ 4 * μ := by
        have := mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (γ j) : (0 : ℝ) ≤ γ j)
        nlinarith
      have h4 : (γ j : ℝ) ≤ 4 * μ / ((nE j : ℝ) / N) := by rw [le_div_iff₀ (hε₂ j)]; exact h3
      exact_mod_cast lt_of_le_of_lt h4 (hKe j)
    have hbK : ∀ j, b j < K := fun j => by
      have h1 : (b j : ℝ) * (w j : ℝ) ≤ B :=
        Finset.single_le_sum (f := fun j => (b j : ℝ) * (w j : ℝ))
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hw k).le) (Finset.mem_univ j)
      have h2 : (b j : ℝ) < μ / (w j : ℝ) := by rw [lt_div_iff₀ (hw j)]; linarith
      exact_mod_cast lt_trans h2 (hKw j)
    let τr : T := (fun j => ⟨γ j, hγK j⟩, ⟨l, Nat.lt_succ_of_le hlμ⟩, fun j => ⟨b j, hbK j⟩)
    refine ⟨pair τr, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [hψq, heq]
    simp only [pair, τr]
    push_cast
    rw [← hBdef]
    have hεqc : ∀ j, ((εq j : ℚ) : ℝ) = (nE j : ℝ) / N + ((t₂ : ℝ) * q) * (δ j : ℝ) :=
      fun j => congrFun hcast j
    simp only [hεqc]
    have hsum : ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N + ((t₂ : ℝ) * q) * (δ j : ℝ)) =
        ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) + ((t₂ : ℝ) * q) * ∑ j, (γ j : ℝ) * (δ j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    field_simp

  obtain ⟨u₁, hu₁, hsub₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((logConcave_eventually A 0).filter_mono (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun t ht => show t ≠ 0 from ne_of_gt ht))
  set v := min u₁ 1 with hv
  have hv0 : 0 < v := lt_min hu₁ one_pos
  obtain ⟨c, -, hcψ⟩ := logConcave_piece ψ hψc A haff le_rfl hv0 (min_le_right _ _)
    (fun t ht => hsub₁ ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)
  have hψ0 : ψ 0 = 1 := by
    have : (fun j => (nE j : ℝ) / N + ((t₂ : ℝ) * 0) * (δ j : ℝ)) = fun j => (nE j : ℝ) / N := by
      funext j; ring
    simp only [ψ, this, hτ, ENNReal.toReal_one]
  have hc1 : (c.1 : ℝ) = 1 := by
    have := hcψ 0 ⟨le_rfl, hv0.le⟩
    rw [hψ0, mul_zero, add_zero] at this
    exact this.symm
  refine ⟨t₂ * v, mul_pos ht₂0 hv0, (c.2 : ℝ) / t₂, fun t ht => ?_⟩
  have hst : t / t₂ ∈ Set.Icc 0 v := by
    refine ⟨div_nonneg ht.1 ht₂0.le, ?_⟩
    rw [div_le_iff₀ ht₂0]
    linarith [ht.2]
  have h1 := hcψ (t / t₂) hst
  have e1 : ψ (t / t₂) = (logTau D e x Y w (fun j => (nE j : ℝ) / N + t * (δ j : ℝ))).toReal := by
    simp only [ψ]
    congr 2
    funext j
    field_simp
  rw [← e1, h1, hc1]
  field_simp

theorem logTau_slope {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (hpos : ∀ j, 0 < nE j)
    (hτ : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1)
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) :
    (logConePoints (e := e) x Y w N nY nE F).Finite ∧
      (logConePoints (e := e) x Y w N nY nE F).Nonempty ∧
      (∀ q ∈ logConePoints (e := e) x Y w N nY nE F, ∑ j, q j * ((nE j : ℝ) / N) = 1) ∧
      ∀ δ : Fin s → ℚ, ∃ q₀ ∈ logConePoints (e := e) x Y w N nY nE F,
        (∀ q ∈ logConePoints (e := e) x Y w N nY nE F,
          ∑ j, q₀ j * (δ j : ℝ) ≤ ∑ j, q j * (δ j : ℝ)) ∧
        HasDerivWithinAt (fun t : ℝ => (logTau D e x Y w
            (fun j => (nE j : ℝ) / N + t * (δ j : ℝ))).toReal)
          (∑ j, q₀ j * (δ j : ℝ)) (Set.Ici 0) 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hε₂ : ∀ j, (0 : ℝ) < (nE j : ℝ) / N := fun j => div_pos (by exact_mod_cast hpos j) hN
  have hone : ∀ q ∈ logConePoints (e := e) x Y w N nY nE F, ∑ j, q j * ((nE j : ℝ) / N) = 1 := by
    rintro q ⟨i, l, b, hl1, hlμ, hb, -, hB, hq⟩
    have hh := logSlope_hom g hS hpos F hF i l b hlμ hb
    have hLB : 0 < (l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ) := by linarith
    have e1 : ∑ j, q j * ((nE j : ℝ) / N) =
        (∑ j, (b (Sum.inr ⟨j, hpos j⟩) : ℝ) * ((nE j : ℝ) / N)) /
          ((l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hq j, dif_pos (hpos j)]
      ring
    rw [e1, div_eq_one_iff_eq hLB.ne']
    linarith
  have hfinite : (logConePoints (e := e) x Y w N nY nE F).Finite := by
    refine Set.Finite.subset (Set.finite_iUnion fun i : Fin m =>
      Set.Finite.biUnion (Finset.range (F.deg + 1)).finite_toSet fun l _ =>
        (((F.f i).coeff (F.deg - l)).support.finite_toSet.image
          (fun b : LogConeVar a nE →₀ ℕ => fun j => if h : 0 < nE j then
            (b (Sum.inr ⟨j, h⟩) : ℝ) / ((l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ))
            else 0))) ?_
    rintro q ⟨i, l, b, hl1, hlμ, hb, -, -, hq⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      ⟨b, hb, funext fun j => (hq j).symm⟩⟩
  obtain ⟨h, hh, hmove⟩ := logSlope_move g hS hpos F hF
  have hne : (logConePoints (e := e) x Y w N nY nE F).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    set c : ℝ := 1 - min h 1 / 2 with hc
    have hmin : 0 < min h 1 := lt_min hh one_pos
    have hminh : min h 1 ≤ h := min_le_left _ _
    have hmin1 : min h 1 ≤ 1 := min_le_right _ _
    have hc0 : 0 < c := by linarith
    have hc1 : c < 1 := by linarith
    have hcpos : ∀ j, 0 < (c • (fun j => (nE j : ℝ) / N)) j := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos hc0 (hε₂ j)
    have hmem : c • (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x Y w := by
      refine hmove _ hcpos (fun j => ?_) (fun q hq => ?_)
      · simp only [Pi.smul_apply, smul_eq_mul]
        have : 1 - h ≤ c := by linarith
        exact mul_le_mul_of_nonneg_right this (hε₂ j).le
      · rw [hemp] at hq
        simp at hq
    have h1 := (logTau_one_le_iff g hS.germ hS.lift hcpos).1 hmem
    rw [logTau_smul _ hc0, hτ, mul_one] at h1
    exact absurd (ENNReal.one_le_ofReal.1 h1) (not_le.2 hc1)
  refine ⟨hfinite, hne, hone, fun δ => ?_⟩
  obtain ⟨q₀, hq₀, hq₀min⟩ := hfinite.toFinset.exists_min_image
    (fun q => ∑ j, q j * (δ j : ℝ)) (hfinite.toFinset_nonempty.2 hne)
  have hq₀' : q₀ ∈ logConePoints (e := e) x Y w N nY nE F := (Set.Finite.mem_toFinset _).1 hq₀
  have hd : ∀ q ∈ logConePoints (e := e) x Y w N nY nE F,
      ∑ j, q₀ j * (δ j : ℝ) ≤ ∑ j, q j * (δ j : ℝ) :=
    fun q hq => hq₀min q ((Set.Finite.mem_toFinset _).2 hq)
  refine ⟨q₀, hq₀', hd, ?_⟩
  obtain ⟨t₃, ht₃, k, hk⟩ := logSlope_affine g hS hpos hτ δ
  have hlow := logSlope_lower g hS hpos hτ F hF hone (fun j => (δ j : ℝ)) _ hd
  have hkd : ∑ j, q₀ j * (δ j : ℝ) ≤ k := by
    obtain ⟨t, h1, h2⟩ := (hlow.and (Ioo_mem_nhdsGT ht₃)).exists
    have h3 := hk t ⟨h2.1.le, h2.2.le⟩
    rw [h3] at h1
    have h4 : t * ∑ j, q₀ j * (δ j : ℝ) ≤ t * k := by linarith
    exact le_of_mul_le_mul_left h4 h2.1
  have hkd' : k ≤ ∑ j, q₀ j * (δ j : ℝ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨s', hs', hle⟩ := logSlope_upper g hS hpos hτ F hF hone (fun j => (δ j : ℝ)) q₀ hq₀'
      (c := (k + ∑ j, q₀ j * (δ j : ℝ)) / 2) (by linarith) ht₃
    rw [hk s' ⟨hs'.1.le, hs'.2.le⟩] at hle
    nlinarith [hs'.1]
  have hkeq : k = ∑ j, q₀ j * (δ j : ℝ) := le_antisymm hkd' hkd
  have haffd : HasDerivAt (fun t : ℝ => 1 + k * t) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).const_add 1
  rw [← hkeq]
  refine haffd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE ht₃] with t ht
    exact hk t ht
  · simpa using hk 0 ⟨le_rfl, ht₃.le⟩

end Tau

theorem logConcaveOn_of_slopes (τ : ℝ → ℝ) (hτ : ContinuousOn τ (Set.Icc 0 1))
    (A : Finset (ℚ × ℚ))
    (haff : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∃ c ∈ A, τ t = (c.1 : ℝ) + (c.2 : ℝ) * t)
    (hslope : ∀ t : ℚ, 0 < t → t < 1 → ∃ dr dl : ℝ, HasDerivWithinAt τ dr (Set.Ici (t : ℝ)) t ∧
      HasDerivWithinAt τ dl (Set.Iic (t : ℝ)) t ∧ dr ≤ dl) :
    ConcaveOn ℝ (Set.Icc 0 1) τ := by
  have main : ∀ x y a b : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * τ x + b * τ y ≤ τ (a * x + b * y) := by
    intro x y a b hx hxy hy ha hb hab
    have ha' : a = 1 - b := by linarith
    have ht : a * x + b * y ∈ Set.Icc x y := by
      constructor
      · rw [ha']; nlinarith [mul_nonneg hb (sub_nonneg.2 hxy.le)]
      · rw [ha']; nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) (sub_nonneg.2 hxy.le)]
    have h1 := logConcave_chord τ hτ A haff hslope hx hxy hy _ ht
    have e : τ x + (τ y - τ x) / (y - x) * (a * x + b * y - x) = a * τ x + b * τ y := by
      have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
      rw [ha']
      field_simp
      ring
    linarith
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with h | h | h
  · exact main x y a b hx.1 h hy.2 ha hb hab
  · subst h
    have e1 : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
    have e2 : a * τ x + b * τ x = τ x := by rw [← add_mul, hab, one_mul]
    rw [e1, e2]
  · have := main y x b a hy.1 h hx.2 hb ha (by linarith)
    rw [show b * y + a * x = a * x + b * y by ring] at this
    linarith

section Gamma

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

def logGamma (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) : Set (Fin s → ℝ) :=
  {q | ∃ (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ), 0 < N ∧ (∀ j, w j = (nY j : ℚ) / N) ∧
    (∀ j, 0 < nE j) ∧ logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1 ∧
    ∃ (_ : IsDomain (logConeBase x Y e N nY nE))
      (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)),
      IsLogConeSystem x Y e N nY nE F ∧ q ∈ logConePoints (e := e) x Y w N nY nE F}

def LogExposes (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (q : Fin s → ℝ) : Prop :=
  q ∈ logGamma (e := e) x Y w ∧ ∑ j, q j * ε j = 1 ∧
    ∀ q' ∈ logGamma (e := e) x Y w, q' ≠ q → 1 < ∑ j, q' j * ε j

def IsLogVertex (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (q : Fin s → ℝ) : Prop :=
  ∃ ε : Fin s → ℚ, (∀ j, 0 < ε j) ∧ LogExposes (e := e) x Y w (fun j => (ε j : ℝ)) q

private theorem logHalf_setting (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N) (hpos : ∀ j, 0 < nE j)
    (hτ : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1) (j₀ : Fin s) :
    IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hεpos : ∀ j, 0 < (nE j : ℝ) / N := fun j => div_pos (by exact_mod_cast hpos j) hN'
  have hmem : (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x Y w := by
    rw [logTau_one_le_iff (g := g) hD hL hεpos, hτ]
  have happ : (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => (w j : ℝ)) (fun j => (nE j : ℝ) / N) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hw j]
      push_cast
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
      field_simp
  refine
    { germ := hD
      preLift := IsLogGermLift.isLogPreLift (g := g) hD hL
      N_pos := hN
      nY_pos := fun j => ?_
      mem := fun i => ?_
      allowed := Or.inl ⟨j₀, hpos j₀⟩
      lift := hL
      w_eq := hw }
  · have h1 := (hL.2.2.1 j).1
    rw [hw j] at h1
    rcases Nat.eq_zero_or_pos (nY j) with h0 | h0
    · rw [h0] at h1; simp at h1
    · exact h0
  · rw [happ, valuativeLevel_smul_weights _ _ _ hN', div_self hN'.ne']
    exact hmem.2 i

private theorem logHalf_point_form (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) :
    ∀ q ∈ logGamma (e := e) x Y w, ∃ (γ : Fin s → ℕ) (l : ℕ) (b : Fin a → ℕ), γ ≠ 0 ∧ 1 ≤ l ∧
      l ≤ logMu D e ∧ ∑ k, (b k : ℝ) * (w k : ℝ) < l ∧
      ∀ j, q j = (γ j : ℝ) / ((l : ℝ) - ∑ k, (b k : ℝ) * (w k : ℝ)) := by
  rintro q ⟨N, nY, nE, hN, hw, hpos, hτ, hdom, F, hF, hq⟩
  obtain ⟨i, l, b, hl1, hlF, -, ⟨j₀, hj₀⟩, hbw, hqj⟩ := hq
  have hS := logHalf_setting g hD hL hN hw hpos hτ j₀.1
  have hrank := logCone_rank hS.toIsLogConeData
  have hdeg : F.deg = logMu D e := by rw [hF.deg_eq]; exact hrank
  refine ⟨fun j => b (Sum.inr ⟨j, hpos j⟩), l, fun k => b (Sum.inl k), ?_, hl1, hdeg ▸ hlF,
    hbw, fun j => ?_⟩
  · intro h0
    apply hj₀
    have := congrFun h0 j₀.1
    simpa using this
  · rw [hqj j, dif_pos (hpos j)]

private theorem logHalf_denominator (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) :
    ∀ Nw : ℕ, 0 < Nw → (∀ j, ∃ k : ℕ, w j = (k : ℚ) / Nw) →
      ∀ q ∈ logGamma (e := e) x Y w, ∀ j, ∃ k : ℕ,
        q j = (k : ℝ) / ((Nw * logMu D e).factorial : ℕ) := by
  intro Nw hNw hwk q hq j
  obtain ⟨γ, l, b, -, -, hlμ, hbw, hqj⟩ := logHalf_point_form g hD hL q hq
  choose c hc using hwk
  have hNw' : (0 : ℝ) < Nw := by exact_mod_cast hNw
  set T : ℕ := ∑ k, b k * c k with hT
  have hsum : ∑ k, (b k : ℝ) * (w k : ℝ) = (T : ℝ) / Nw := by
    rw [hT, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc k]
    push_cast
    ring
  have hTl : T < l * Nw := by
    rw [hsum, div_lt_iff₀ hNw'] at hbw
    exact_mod_cast hbw
  set K : ℕ := l * Nw - T with hK
  have hKpos : 0 < K := Nat.sub_pos_of_lt hTl
  have hKle : K ≤ Nw * logMu D e := by
    have : l * Nw ≤ logMu D e * Nw := Nat.mul_le_mul_right _ hlμ
    rw [hK, mul_comm Nw]
    omega
  have hKdvd : K ∣ (Nw * logMu D e).factorial := Nat.dvd_factorial hKpos hKle
  have hKR : (K : ℝ) = l * Nw - T := by
    rw [hK, Nat.cast_sub hTl.le]
    push_cast
    ring
  have hKR0 : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  refine ⟨γ j * Nw * ((Nw * logMu D e).factorial / K), ?_⟩
  rw [hqj j, hsum]
  have hF0 : ((Nw * logMu D e).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div hKdvd hKR0]
  have hden : (l : ℝ) - (T : ℝ) / Nw = (K : ℝ) / Nw := by
    rw [hKR]
    field_simp
  rw [hden]
  field_simp

private theorem logHalf_tau_rat (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    (v : Fin s → ℚ) (hv : ∀ j, 0 < v j) (hfin : logTau D e x Y w (fun j => (v j : ℝ)) ≠ ⊤) :
    ∃ c : ℚ, 0 < c ∧ (logTau D e x Y w (fun j => (v j : ℝ))).toReal = c := by
  obtain ⟨γ, l, b, hγ, hl1, -, hB, heq⟩ := logTau_eq_point g hD hL v hv hfin
  refine ⟨(∑ j, (γ j : ℚ) * v j) / ((l : ℚ) - ∑ j, (b j : ℚ) * w j), ?_, ?_⟩
  · have hBq : ∑ j, (b j : ℚ) * w j < l := by
      have : ((∑ j, (b j : ℚ) * w j : ℚ) : ℝ) < ((l : ℚ) : ℝ) := by push_cast; exact hB
      exact_mod_cast this
    obtain ⟨j₁, hj₁⟩ : ∃ j, γ j ≠ 0 := by
      by_contra h
      push Not at h
      exact hγ (funext h)
    have hG : 0 < ∑ j, (γ j : ℚ) * v j :=
      lt_of_lt_of_le (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj₁) (hv j₁))
        (Finset.single_le_sum (f := fun j => (γ j : ℚ) * v j)
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hv k).le) (Finset.mem_univ j₁))
    exact div_pos hG (sub_pos.2 hBq)
  · rw [heq]
    push_cast
    rfl

private theorem logHalf_cone_at (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    (ε₃ : Fin s → ℚ) (hpos : ∀ j, 0 < ε₃ j) (hτ : logTau D e x Y w (fun j => (ε₃ j : ℝ)) = 1)
    (j₀ : Fin s) :
    ∃ (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ), 0 < N ∧ (∀ j, w j = (nY j : ℚ) / N) ∧
      (∀ j, 0 < nE j) ∧ (fun j => (ε₃ j : ℝ)) = (fun j => (nE j : ℝ) / N) ∧
      IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE := by
  obtain ⟨K, hK, n, hn⟩ := logPoint_commonDen (Fin.append w ε₃) (fun k => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; exact (hL.2.2.1 j).1.le
    · rw [Fin.append_right]; exact (hpos j).le)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hw : ∀ j, w j = (n (Fin.castAdd s j) : ℚ) / K := fun j => by
    have h1 := hn (Fin.castAdd s j)
    rw [Fin.append_left] at h1
    exact Rat.cast_injective (α := ℝ) (by push_cast; exact h1)
  have hε : (fun j => (ε₃ j : ℝ)) = (fun j => (n (Fin.natAdd a j) : ℝ) / K) := by
    funext j
    have h1 := hn (Fin.natAdd a j)
    rw [Fin.append_right] at h1
    exact h1
  have hposE : ∀ j, 0 < n (Fin.natAdd a j) := fun j => by
    have h1 : (0 : ℝ) < (ε₃ j : ℝ) := by exact_mod_cast hpos j
    rw [congrFun hε j] at h1
    have h2 : (0 : ℝ) < n (Fin.natAdd a j) := by
      by_contra h3
      push Not at h3
      have : (n (Fin.natAdd a j) : ℝ) / K ≤ 0 := div_nonpos_of_nonpos_of_nonneg h3 hKR.le
      linarith
    exact_mod_cast h2
  refine ⟨K, fun j => n (Fin.castAdd s j), fun j => n (Fin.natAdd a j), hK, hw, hposE, hε, ?_⟩
  exact logHalf_setting g hD hL hK hw hposE (by rw [← hε]; exact hτ) j₀

private theorem logHalf_concave_bound {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Icc 0 1) φ) {d₀ : ℝ}
    (hd : HasDerivWithinAt φ d₀ (Set.Ici 0) 0) : φ 1 ≤ φ 0 + d₀ := by
  have hT := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ)) (lt_irrefl (0 : ℝ))).1
    (hd.mono Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), φ 1 - φ 0 ≤ slope φ 0 h := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with h hh
    have hc := hφ.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 hh.2) hh.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
    rw [slope_def_field, sub_zero, le_div_iff₀ hh.1]
    nlinarith
  have := ge_of_tendsto hT hev
  linarith

private theorem logHalf_affine_family (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) (P₀ D' : Fin s → ℚ) (mm : Fin s → ℝ)
    (hm : ∀ j, 0 < mm j)
    (hmle : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ j, mm j ≤ (P₀ j : ℝ) + t * (D' j : ℝ))
    (Mb : ℝ) (hMb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (logTau D e x Y w (fun j => (P₀ j : ℝ) + t * (D' j : ℝ))).toReal ≤ Mb)
    (hfin : ∀ ε : Fin s → ℝ, (∀ j, 0 < ε j) → logTau D e x Y w ε ≠ ⊤) :
    ∃ A : Finset (ℚ × ℚ), ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∃ c ∈ A,
      (logTau D e x Y w (fun j => (P₀ j : ℝ) + (t : ℝ) * (D' j : ℝ))).toReal =
        (c.1 : ℝ) + (c.2 : ℝ) * t := by
  have hw : ∀ j, (0 : ℝ) < (w j : ℝ) := fun j => by exact_mod_cast (hL.2.2.1 j).1
  set μ := logMu D e with hμ
  have hMb0 : 0 ≤ Mb := le_trans ENNReal.toReal_nonneg (hMb 0 le_rfl zero_le_one)
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ j, (μ : ℝ) / (w j : ℝ) + ∑ j, Mb * μ / mm j)
  have hKw : ∀ j, (μ : ℝ) / (w j : ℝ) < K := fun j => by
    have h1 : (μ : ℝ) / (w j : ℝ) ≤ ∑ j, (μ : ℝ) / (w j : ℝ) :=
      Finset.single_le_sum (f := fun j => (μ : ℝ) / (w j : ℝ))
        (fun k _ => div_nonneg (Nat.cast_nonneg _) (hw k).le) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, Mb * μ / mm j :=
      Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg hMb0 (Nat.cast_nonneg _)) (hm k).le
    linarith
  have hKe : ∀ j, Mb * μ / mm j < K := fun j => by
    have h1 : Mb * μ / mm j ≤ ∑ j, Mb * μ / mm j :=
      Finset.single_le_sum (f := fun j => Mb * μ / mm j)
        (fun k _ => div_nonneg (mul_nonneg hMb0 (Nat.cast_nonneg _)) (hm k).le) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, (μ : ℝ) / (w j : ℝ) :=
      Finset.sum_nonneg fun k _ => div_nonneg (Nat.cast_nonneg _) (hw k).le
    linarith
  let T := (Fin s → Fin K) × Fin (μ + 1) × (Fin a → Fin K)
  let pair : T → ℚ × ℚ := fun τr =>
    ((∑ j, ((τr.1 j : ℕ) : ℚ) * P₀ j) / (((τr.2.1 : ℕ) : ℚ) - ∑ j, ((τr.2.2 j : ℕ) : ℚ) * w j),
      (∑ j, ((τr.1 j : ℕ) : ℚ) * D' j) / (((τr.2.1 : ℕ) : ℚ) - ∑ j, ((τr.2.2 j : ℕ) : ℚ) * w j))
  refine ⟨Finset.univ.image pair, fun t ht0 ht1 => ?_⟩
  have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  set εt : Fin s → ℚ := fun j => P₀ j + t * D' j with hεtdef
  have hεtc : ∀ j, ((εt j : ℚ) : ℝ) = (P₀ j : ℝ) + (t : ℝ) * (D' j : ℝ) := fun j => by
    simp only [hεtdef]; push_cast; ring
  have hcast : (fun j => (εt j : ℝ)) = fun j => (P₀ j : ℝ) + (t : ℝ) * (D' j : ℝ) :=
    funext hεtc
  have hεt : ∀ j, 0 < εt j := fun j => by
    have h1 := lt_of_lt_of_le (hm j) (hmle t ht0' ht1' j)
    rw [← hεtc] at h1
    exact_mod_cast h1
  have hfin' : logTau D e x Y w (fun j => (εt j : ℝ)) ≠ ⊤ :=
    hfin _ fun j => by exact_mod_cast hεt j
  obtain ⟨γ, l, b, -, hl1, hlμ, hB, heq⟩ := logTau_eq_point g hD hL εt hεt hfin'
  have hval : (logTau D e x Y w (fun j => (P₀ j : ℝ) + (t : ℝ) * (D' j : ℝ))).toReal =
      (∑ j, (γ j : ℝ) * (εt j : ℝ)) / ((l : ℝ) - ∑ j, (b j : ℝ) * (w j : ℝ)) := by
    rw [← hcast]; exact heq
  set B := ∑ j, (b j : ℝ) * (w j : ℝ) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j).le
  have hl0 : (0 : ℝ) < (l : ℝ) - B := by linarith
  have hlμ' : (l : ℝ) ≤ μ := by exact_mod_cast hlμ
  have hG : (∑ j, (γ j : ℝ) * (εt j : ℝ)) ≤ Mb * μ := by
    have h1 := hMb t ht0' ht1'
    rw [hval, div_le_iff₀ hl0] at h1
    nlinarith
  have hγK : ∀ j, γ j < K := fun j => by
    have h1 : (γ j : ℝ) * (εt j : ℝ) ≤ ∑ j, (γ j : ℝ) * (εt j : ℝ) :=
      Finset.single_le_sum (f := fun j => (γ j : ℝ) * (εt j : ℝ))
        (fun k _ => mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (hεt k).le))
        (Finset.mem_univ j)
    have h2 : mm j ≤ (εt j : ℝ) := by rw [hεtc]; exact hmle t ht0' ht1' j
    have h3 : (γ j : ℝ) * mm j ≤ Mb * μ := by
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (γ j) : (0 : ℝ) ≤ γ j)
      linarith
    have h4 : (γ j : ℝ) ≤ Mb * μ / mm j := by rw [le_div_iff₀ (hm j)]; exact h3
    exact_mod_cast lt_of_le_of_lt h4 (hKe j)
  have hbK : ∀ j, b j < K := fun j => by
    have h1 : (b j : ℝ) * (w j : ℝ) ≤ B :=
      Finset.single_le_sum (f := fun j => (b j : ℝ) * (w j : ℝ))
        (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hw k).le) (Finset.mem_univ j)
    have h2 : (b j : ℝ) < μ / (w j : ℝ) := by rw [lt_div_iff₀ (hw j)]; linarith
    exact_mod_cast lt_trans h2 (hKw j)
  let τr : T := (fun j => ⟨γ j, hγK j⟩, ⟨l, Nat.lt_succ_of_le hlμ⟩, fun j => ⟨b j, hbK j⟩)
  refine ⟨pair τr, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  rw [hval]
  simp only [pair, τr]
  push_cast
  rw [← hBdef]
  simp only [hεtc]
  have hsum : ∑ j, (γ j : ℝ) * ((P₀ j : ℝ) + (t : ℝ) * (D' j : ℝ)) =
      ∑ j, (γ j : ℝ) * (P₀ j : ℝ) + (t : ℝ) * ∑ j, (γ j : ℝ) * (D' j : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  field_simp

private theorem logHalf_segment_concave (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) (P₀ P₁ : Fin s → ℚ) (h0 : ∀ j, 0 < P₀ j)
    (h1 : ∀ j, 0 < P₁ j) (j₀ : Fin s)
    (hfin : ∀ ε : Fin s → ℝ, (∀ j, 0 < ε j) → logTau D e x Y w ε ≠ ⊤)
    (hcont : ContinuousOn (fun ε => (logTau D e x Y w ε).toReal) {ε | ∀ j, 0 < ε j}) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun t : ℝ =>
      (logTau D e x Y w (fun j => (P₀ j : ℝ) + t * ((P₁ j : ℝ) - P₀ j))).toReal) := by
  set D' : Fin s → ℚ := fun j => P₁ j - P₀ j with hD'def
  have hD'c : ∀ j, ((D' j : ℚ) : ℝ) = (P₁ j : ℝ) - P₀ j := fun j => by
    simp only [hD'def]; push_cast; ring
  have h0' : ∀ j, (0 : ℝ) < P₀ j := fun j => by exact_mod_cast h0 j
  have h1' : ∀ j, (0 : ℝ) < P₁ j := fun j => by exact_mod_cast h1 j
  have hmin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ j,
      min (P₀ j : ℝ) (P₁ j) ≤ (P₀ j : ℝ) + t * ((P₁ j : ℝ) - P₀ j) := by
    intro t ht0 ht1 j
    have e : (P₀ j : ℝ) + t * ((P₁ j : ℝ) - P₀ j) = (1 - t) * P₀ j + t * P₁ j := by ring
    rw [e]
    have ha := min_le_left (P₀ j : ℝ) (P₁ j)
    have hb := min_le_right (P₀ j : ℝ) (P₁ j)
    nlinarith
  have hmpos : ∀ j, 0 < min (P₀ j : ℝ) (P₁ j) := fun j => lt_min (h0' j) (h1' j)
  have hpt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ j, 0 < (P₀ j : ℝ) + t * ((P₁ j : ℝ) - P₀ j) :=
    fun t ht0 ht1 j => lt_of_lt_of_le (hmpos j) (hmin t ht0 ht1 j)
  have hsumpos : ∀ j, 0 < (P₀ j : ℝ) + P₁ j := fun j => by linarith [h0' j, h1' j]
  set Mb := (logTau D e x Y w (fun j => (P₀ j : ℝ) + P₁ j)).toReal with hMbdef
  have hMb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (logTau D e x Y w (fun j => (P₀ j : ℝ) + t * (D' j : ℝ))).toReal ≤ Mb := by
    intro t ht0 ht1
    refine ENNReal.toReal_mono (hfin _ hsumpos) (logTau_mono fun j => ?_)
    rw [hD'c]
    have e : (P₀ j : ℝ) + t * ((P₁ j : ℝ) - P₀ j) = (1 - t) * P₀ j + t * P₁ j := by ring
    rw [e]
    nlinarith [h0' j, h1' j]
  obtain ⟨A, hA⟩ := logHalf_affine_family g hD hL P₀ D' (fun j => min (P₀ j : ℝ) (P₁ j)) hmpos
    (fun t ht0 ht1 j => by rw [hD'c]; exact hmin t ht0 ht1 j) Mb hMb hfin
  have hfun : ∀ t : ℝ, (fun j => (P₀ j : ℝ) + t * ((P₁ j : ℝ) - P₀ j)) =
      fun j => (P₀ j : ℝ) + t * (D' j : ℝ) := fun t => funext fun j => by rw [hD'c]
  refine logConcaveOn_of_slopes _ ?_ A ?_ ?_
  · have hf : Continuous (fun t : ℝ => fun j => (P₀ j : ℝ) + t * ((P₁ j : ℝ) - P₀ j)) :=
      continuous_pi fun j => continuous_const.add (continuous_id.mul continuous_const)
    exact hcont.comp hf.continuousOn fun t ht => hpt t ht.1 ht.2
  · intro t ht0 ht1
    obtain ⟨c, hc, heq⟩ := hA t ht0 ht1
    exact ⟨c, hc, by simp only [hfun]; exact heq⟩
  · intro t ht0 ht1
    have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
    have ht1' : (t : ℝ) < 1 := by exact_mod_cast ht1
    set Pt : Fin s → ℚ := fun j => P₀ j + t * D' j with hPtdef
    have hPtc : ∀ j, ((Pt j : ℚ) : ℝ) = (P₀ j : ℝ) + (t : ℝ) * ((P₁ j : ℝ) - P₀ j) := fun j => by
      simp only [hPtdef]; push_cast; rw [hD'c]
    have hPt : ∀ j, 0 < Pt j := fun j => by
      have := hpt t ht0'.le ht1'.le j
      rw [← hPtc] at this
      exact_mod_cast this
    have hPtR : ∀ j, (0 : ℝ) < Pt j := fun j => by exact_mod_cast hPt j
    obtain ⟨c, hc0, hcτ⟩ := logHalf_tau_rat g hD hL Pt hPt (hfin _ hPtR)
    have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
    have hτPt : logTau D e x Y w (fun j => (Pt j : ℝ)) = ENNReal.ofReal c := by
      rw [← hcτ, ENNReal.ofReal_toReal (hfin _ hPtR)]
    set ε₃ : Fin s → ℚ := fun j => Pt j / c with hε₃def
    have hε₃ : ∀ j, 0 < ε₃ j := fun j => div_pos (hPt j) hc0
    have hε₃v : (fun j => (ε₃ j : ℝ)) = (c : ℝ)⁻¹ • fun j => (Pt j : ℝ) := by
      funext j
      simp only [hε₃def, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hτ₃ : logTau D e x Y w (fun j => (ε₃ j : ℝ)) = 1 := by
      rw [hε₃v, logTau_smul _ (inv_pos.2 hc0'), hτPt, ← ENNReal.ofReal_mul (inv_pos.2 hc0').le,
        inv_mul_cancel₀ hc0'.ne', ENNReal.ofReal_one]
    obtain ⟨N, nY, nE, hN, hwN, hposE, hε₃eq, hS⟩ := logHalf_cone_at g hD hL ε₃ hε₃ hτ₃ j₀
    have hτN : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1 := by rw [← hε₃eq]; exact hτ₃
    obtain ⟨hprime, -⟩ := logConeBase_equiv hS.toIsLogConeData
    have : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := hprime
    have : IsDomain (logConeBase x Y e N nY nE) := Ideal.Quotient.isDomain _
    obtain ⟨F, hF, -⟩ := logCone_exists_system hS.toIsLogConeData
    obtain ⟨-, -, -, hder⟩ := logTau_slope g hS hposE hτN F hF
    set δp : Fin s → ℚ := fun j => D' j / c with hδpdef
    set δm : Fin s → ℚ := fun j => -(D' j / c) with hδmdef
    obtain ⟨q₀, hq₀, hq₀min, hd₀⟩ := hder δp
    obtain ⟨q₁, hq₁, -, hd₁⟩ := hder δm
    have hnE : ∀ j, (nE j : ℝ) / N = ((P₀ j : ℝ) + (t : ℝ) * ((P₁ j : ℝ) - P₀ j)) / c := fun j => by
      rw [← congrFun hε₃eq j]
      show ((Pt j / c : ℚ) : ℝ) = _
      rw [Rat.cast_div, hPtc]
    have hvec : ∀ y : ℝ, (fun j => (P₀ j : ℝ) + y * ((P₁ j : ℝ) - P₀ j)) =
        (c : ℝ) • fun j => (nE j : ℝ) / N + (y - t) * (δp j : ℝ) := fun y => by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, hnE, hδpdef]
      push_cast
      rw [hD'c]
      field_simp
      ring
    have hvec' : ∀ y : ℝ, (fun j => (P₀ j : ℝ) + y * ((P₁ j : ℝ) - P₀ j)) =
        (c : ℝ) • fun j => (nE j : ℝ) / N + (t - y) * (δm j : ℝ) := fun y => by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, hnE, hδmdef]
      push_cast
      rw [hD'c]
      field_simp
      ring
    have hφ : (fun y : ℝ => (logTau D e x Y w
        (fun j => (P₀ j : ℝ) + y * ((P₁ j : ℝ) - P₀ j))).toReal) =
        fun y => (c : ℝ) * (logTau D e x Y w
          (fun j => (nE j : ℝ) / N + (y - t) * (δp j : ℝ))).toReal := by
      funext y
      rw [hvec y, logTau_smul _ hc0', ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0'.le]
    have hφ' : (fun y : ℝ => (logTau D e x Y w
        (fun j => (P₀ j : ℝ) + y * ((P₁ j : ℝ) - P₀ j))).toReal) =
        fun y => (c : ℝ) * (logTau D e x Y w
          (fun j => (nE j : ℝ) / N + (t - y) * (δm j : ℝ))).toReal := by
      funext y
      rw [hvec' y, logTau_smul _ hc0', ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0'.le]
    refine ⟨(c : ℝ) * ∑ j, q₀ j * (δp j : ℝ), (c : ℝ) * (∑ j, q₁ j * (δm j : ℝ)) * (-1), ?_, ?_, ?_⟩
    · rw [hφ]
      have hg : HasDerivWithinAt (fun y : ℝ => y - t) 1 (Set.Ici (t : ℝ)) t :=
        (hasDerivWithinAt_id _ _).sub_const _
      have hd₀' : HasDerivWithinAt (fun h : ℝ => (logTau D e x Y w
          (fun j => (nE j : ℝ) / N + h * (δp j : ℝ))).toReal) (∑ j, q₀ j * (δp j : ℝ))
          (Set.Ici 0) ((fun y : ℝ => y - t) t) := by simpa using hd₀
      have := (HasDerivWithinAt.comp (h := fun y : ℝ => y - t) (t : ℝ) hd₀' hg
        (fun y hy => Set.mem_Ici.2 (sub_nonneg.2 hy))).const_mul (c : ℝ)
      simpa [Function.comp_def] using this
    · rw [hφ']
      have hg : HasDerivWithinAt (fun y : ℝ => (t : ℝ) - y) (-1) (Set.Iic (t : ℝ)) t :=
        (hasDerivWithinAt_id (t : ℝ) _).const_sub (t : ℝ)
      have hd₁' : HasDerivWithinAt (fun h : ℝ => (logTau D e x Y w
          (fun j => (nE j : ℝ) / N + h * (δm j : ℝ))).toReal) (∑ j, q₁ j * (δm j : ℝ))
          (Set.Ici 0) ((fun y : ℝ => (t : ℝ) - y) t) := by simpa using hd₁
      have := (HasDerivWithinAt.comp (h := fun y : ℝ => (t : ℝ) - y) (t : ℝ) hd₁' hg
        (fun y hy => Set.mem_Ici.2 (sub_nonneg.2 hy))).const_mul (c : ℝ)
      simpa [Function.comp_def, mul_assoc] using this
    · have h2 := hq₀min q₁ hq₁
      have e1 : ∑ j, q₁ j * (δm j : ℝ) = -∑ j, q₁ j * (δp j : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hδmdef, hδpdef]
        push_cast
        ring
      rw [e1]
      nlinarith

private theorem logHalf_upper_rat (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (hpos : ∀ j, 0 < nE j)
    (hτ : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1)
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) {q : Fin s → ℝ}
    (hq : q ∈ logConePoints (e := e) x Y w N nY nE F) (v : Fin s → ℚ) (hv : ∀ j, 0 < v j) :
    (logTau D e x Y w (fun j => (v j : ℝ))).toReal ≤ ∑ j, q j * (v j : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hε₂ : ∀ j, (0 : ℝ) < (nE j : ℝ) / N := fun j => div_pos (by exact_mod_cast hpos j) hN
  have hcont := logTau_continuousOn g hD hL hε₂ (by rw [hτ]; exact ENNReal.one_ne_top)
  obtain ⟨i, l, b, -, -, -, ⟨j₀, -⟩, -, -⟩ := id hq
  set P₀ : Fin s → ℚ := fun j => (nE j : ℚ) / N with hP₀def
  have hP₀c : ∀ j, ((P₀ j : ℚ) : ℝ) = (nE j : ℝ) / N := fun j => by simp [hP₀def]
  have hP₀ : ∀ j, 0 < P₀ j := fun j => by
    have := hε₂ j
    rw [← hP₀c] at this
    exact_mod_cast this
  have hconc := logHalf_segment_concave g hD hL P₀ v hP₀ hv j₀.1 hcont.1 hcont.2
  obtain ⟨-, -, hone, hder⟩ := logTau_slope g hS hpos hτ F hF
  obtain ⟨q₀, hq₀, hmin, hd⟩ := hder (fun j => v j - P₀ j)
  have hfun : (fun t : ℝ => (logTau D e x Y w
      (fun j => (P₀ j : ℝ) + t * ((v j : ℝ) - P₀ j))).toReal) =
      fun t : ℝ => (logTau D e x Y w
        (fun j => (nE j : ℝ) / N + t * (((v j - P₀ j : ℚ)) : ℝ))).toReal := by
    funext t
    congr 2
    funext j
    push_cast
    rw [hP₀c]
  have hb := logHalf_concave_bound hconc (by rw [hfun]; exact hd)
  have e0 : (fun j => (P₀ j : ℝ) + (0 : ℝ) * ((v j : ℝ) - P₀ j)) = fun j => (nE j : ℝ) / N := by
    funext j; rw [hP₀c]; ring
  have e1 : (fun j => (P₀ j : ℝ) + (1 : ℝ) * ((v j : ℝ) - P₀ j)) = fun j => (v j : ℝ) := by
    funext j; ring
  simp only [e0, e1, hτ, ENNReal.toReal_one] at hb
  have h2 := hmin q hq
  have h3 : ∑ j, q j * (((v j - P₀ j : ℚ)) : ℝ) = ∑ j, q j * (v j : ℝ) - 1 := by
    rw [← hone q hq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [hP₀c]
    ring
  linarith

private theorem logHalf_upper (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE) (hpos : ∀ j, 0 < nE j)
    (hτ : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1)
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) {q : Fin s → ℝ}
    (hq : q ∈ logConePoints (e := e) x Y w N nY nE F) (ε' : Fin s → ℝ) (hε' : ∀ j, 0 < ε' j) :
    (logTau D e x Y w ε').toReal ≤ ∑ j, q j * ε' j := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hε₂ : ∀ j, (0 : ℝ) < (nE j : ℝ) / N := fun j => div_pos (by exact_mod_cast hpos j) hN
  have hcont := logTau_continuousOn g hD hL hε₂ (by rw [hτ]; exact ENNReal.one_ne_top)
  by_contra hlt
  push Not at hlt
  have hU : IsOpen {ε : Fin s → ℝ | ∀ j, 0 < ε j} := by
    have : {ε : Fin s → ℝ | ∀ j, 0 < ε j} = ⋂ j, {ε | 0 < ε j} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hc : ContinuousOn (fun ε : Fin s → ℝ => (logTau D e x Y w ε).toReal - ∑ j, q j * ε j)
      {ε | ∀ j, 0 < ε j} :=
    hcont.2.sub (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j)).continuousOn
  have hV := hc.isOpen_inter_preimage hU isOpen_Ioi (t := Set.Ioi 0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV ε'
    ⟨hε', by simp only [Set.mem_preimage, Set.mem_Ioi]; linarith⟩
  have hex : ∀ j, ∃ qj : ℚ, ε' j < qj ∧ (qj : ℝ) < ε' j + r / 2 :=
    fun j => exists_rat_btwn (by linarith)
  choose v hv1 hv2 using hex
  have hvball : (fun j => (v j : ℝ)) ∈ Metric.ball ε' r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv1 j, hv2 j]
  have h1 := (hball hvball).2
  simp only [Set.mem_preimage, Set.mem_Ioi] at h1
  have hvpos : ∀ j, 0 < v j := fun j => by exact_mod_cast lt_trans (hε' j) (hv1 j)
  have h2 := logHalf_upper_rat g hD hL hS hpos hτ F hF hq v hvpos
  linarith

private theorem logHalf_vertex_finite (hden : ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ q ∈ logGamma (e := e) x Y w,
    ∀ j, ∃ k : ℕ, q j = (k : ℝ) / D₀) : {q | IsLogVertex (e := e) x Y w q}.Finite := by
  obtain ⟨D₀, hD₀, hk⟩ := hden
  have hD₀' : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
  have hVΓ : ∀ q ∈ {q | IsLogVertex (e := e) x Y w q}, q ∈ logGamma (e := e) x Y w :=
    fun q ⟨_, _, hexp⟩ => hexp.1
  let φ : (Fin s → ℝ) → (Fin s → ℕ) := fun q j => ⌊q j * D₀⌋₊
  have hφ : ∀ q ∈ logGamma (e := e) x Y w, ∀ j, q j = (φ q j : ℝ) / D₀ := by
    intro q hq j
    obtain ⟨k, hkq⟩ := hk q hq j
    simp only [φ, hkq]
    rw [div_mul_cancel₀ _ hD₀'.ne', Nat.floor_natCast]
  have hinj : Set.InjOn φ {q | IsLogVertex (e := e) x Y w q} := by
    intro q₁ h₁ q₂ h₂ heq
    funext j
    rw [hφ q₁ (hVΓ q₁ h₁) j, hφ q₂ (hVΓ q₂ h₂) j, heq]
  have hanti : IsAntichain (· ≤ ·) (φ '' {q | IsLogVertex (e := e) x Y w q}) := by
    rintro _ ⟨q₁, h₁, rfl⟩ _ ⟨q₂, h₂, rfl⟩ hne hle
    have hne' : q₁ ≠ q₂ := fun h => hne (by rw [h])
    have hq₂ := hVΓ q₂ h₂
    obtain ⟨ε, hεpos, hexp⟩ := h₂
    have hlt := hexp.2.2 q₁ (hVΓ q₁ h₁) hne'
    have hle' : ∑ j, q₁ j * (ε j : ℝ) ≤ ∑ j, q₂ j * (ε j : ℝ) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ ?_
      · rw [hφ q₁ (hVΓ q₁ h₁) j, hφ q₂ hq₂ j]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle j) hD₀'.le
      · exact_mod_cast (hεpos j).le
    linarith [hexp.2.1]
  exact Set.Finite.of_finite_image (WellQuasiOrderedLE.finite_of_isAntichain hanti) hinj

theorem logOmega_eq_halfspaces (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w) :
    logOmega (e := e) x Y w =
        {ε | (∀ j, 0 ≤ ε j) ∧ ∀ q ∈ logGamma (e := e) x Y w, 1 ≤ ∑ j, q j * ε j} ∧
      (∀ q ∈ logGamma (e := e) x Y w, ∃ (γ : Fin s → ℕ) (l : ℕ) (b : Fin a → ℕ), γ ≠ 0 ∧ 1 ≤ l ∧
        l ≤ logMu D e ∧ ∑ k, (b k : ℝ) * (w k : ℝ) < l ∧
        ∀ j, q j = (γ j : ℝ) / ((l : ℝ) - ∑ k, (b k : ℝ) * (w k : ℝ))) ∧
      (∀ Nw : ℕ, 0 < Nw → (∀ j, ∃ k : ℕ, w j = (k : ℚ) / Nw) →
        ∀ q ∈ logGamma (e := e) x Y w, ∀ j, ∃ k : ℕ, q j = (k : ℝ) / ((Nw * logMu D e).factorial : ℕ)) ∧
      {q | IsLogVertex (e := e) x Y w q}.Finite := by
  have hform := logHalf_point_form g hD hL
  have hden := logHalf_denominator g hD hL
  have hq0 : ∀ q ∈ logGamma (e := e) x Y w, ∀ j, 0 ≤ q j := by
    intro q hq j
    obtain ⟨γ, l, b, -, -, -, hB, hqj⟩ := hform q hq
    rw [hqj j]
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨?_, hform, hden, ?_⟩
  · ext ε
    constructor
    · intro hε
      refine ⟨hε.1, fun q hq => ?_⟩
      have hq' := hq
      obtain ⟨N, nY, nE, hN, hw, hpos, hτ, hdom, F, hF, hqF⟩ := hq'
      obtain ⟨i, l, b, -, -, -, ⟨j₀, -⟩, -, -⟩ := id hqF
      have hS := logHalf_setting g hD hL hN hw hpos hτ j₀.1
      have hup := logHalf_upper g hD hL hS hpos hτ F hF hqF
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hε₂ : ∀ j, (0 : ℝ) < (nE j : ℝ) / N := fun j => div_pos (by exact_mod_cast hpos j) hN'
      have hfin := (logTau_continuousOn g hD hL hε₂ (by rw [hτ]; exact ENNReal.one_ne_top)).1
      by_contra hlt
      push Not at hlt
      set S := ∑ j, q j with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hq0 q hq j
      set η := (1 - ∑ j, q j * ε j) / (S + 1) with hη
      have hη0 : 0 < η := div_pos (by linarith) (by linarith)
      set εη : Fin s → ℝ := ε + fun _ => η with hεη
      have hpos' : ∀ j, 0 < εη j := fun j => by
        simp only [hεη, Pi.add_apply]; linarith [hε.1 j]
      have hmem : εη ∈ logOmega (e := e) x Y w :=
        logOmega_add_nonneg hε (fun _ => hη0.le)
      have h1 := (logTau_one_le_iff g hD hL hpos').1 hmem
      have h2 : (1 : ℝ) ≤ (logTau D e x Y w εη).toReal := by
        have := ENNReal.toReal_mono (hfin _ hpos') h1
        simpa using this
      have h3 := hup _ hpos'
      have h4 : ∑ j, q j * εη j = ∑ j, q j * ε j + η * S := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [hεη, Pi.add_apply]; ring
      have h5 : η * S < 1 - ∑ j, q j * ε j := by
        rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · rintro ⟨hε0, hεq⟩
      by_contra hnot
      rcases isEmpty_or_nonempty (Fin s) with hs | ⟨⟨j₀⟩⟩
      · obtain ⟨M, hM⟩ := logOmega_const_mem g hD hL
        apply hnot
        convert hM M le_rfl using 1
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (logOmega_isClosed g hD hL).isOpen_compl ε hnot
        have hex : ∀ j, ∃ qj : ℚ, ε j < qj ∧ (qj : ℝ) < ε j + r / 2 :=
          fun j => exists_rat_btwn (by linarith)
        choose v hv1 hv2 using hex
        have hvball : (fun j => (v j : ℝ)) ∈ Metric.ball ε r := by
          rw [Metric.mem_ball, dist_pi_lt_iff hr]
          intro j
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hv1 j, hv2 j]
        have hvnot : (fun j => (v j : ℝ)) ∉ logOmega (e := e) x Y w := hball hvball
        have hvpos : ∀ j, 0 < v j := fun j => by exact_mod_cast lt_of_le_of_lt (hε0 j) (hv1 j)
        have hvposR : ∀ j, (0 : ℝ) < v j := fun j => by exact_mod_cast hvpos j
        have hlt1 : logTau D e x Y w (fun j => (v j : ℝ)) < 1 := by
          by_contra hge
          exact hvnot ((logTau_one_le_iff g hD hL hvposR).2 (not_lt.1 hge))
        have hfinv : logTau D e x Y w (fun j => (v j : ℝ)) ≠ ⊤ := ne_top_of_lt hlt1
        obtain ⟨c, hc0, hcτ⟩ := logHalf_tau_rat g hD hL v hvpos hfinv
        have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
        have hc1 : (c : ℝ) < 1 := by
          have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt1
          rwa [hcτ, ENNReal.toReal_one] at this
        have hτv : logTau D e x Y w (fun j => (v j : ℝ)) = ENNReal.ofReal c := by
          rw [← hcτ, ENNReal.ofReal_toReal hfinv]
        set ε₃ : Fin s → ℚ := fun j => v j / c with hε₃def
        have hε₃ : ∀ j, 0 < ε₃ j := fun j => div_pos (hvpos j) hc0
        have hε₃v : (fun j => (ε₃ j : ℝ)) = (c : ℝ)⁻¹ • fun j => (v j : ℝ) := by
          funext j
          simp only [hε₃def, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        have hτ₃ : logTau D e x Y w (fun j => (ε₃ j : ℝ)) = 1 := by
          rw [hε₃v, logTau_smul _ (inv_pos.2 hc0'), hτv,
            ← ENNReal.ofReal_mul (inv_pos.2 hc0').le, inv_mul_cancel₀ hc0'.ne', ENNReal.ofReal_one]
        obtain ⟨N, nY, nE, hN, hwN, hposE, hε₃eq, hS⟩ := logHalf_cone_at g hD hL ε₃ hε₃ hτ₃ j₀
        have hτN : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1 := by rw [← hε₃eq]; exact hτ₃
        obtain ⟨hprime, -⟩ := logConeBase_equiv hS.toIsLogConeData
        have : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := hprime
        have hdom : IsDomain (logConeBase x Y e N nY nE) := Ideal.Quotient.isDomain _
        obtain ⟨F, hF, -⟩ := logCone_exists_system hS.toIsLogConeData
        obtain ⟨-, ⟨q, hq⟩, hone, -⟩ := logTau_slope g hS hposE hτN F hF
        have hqΓ : q ∈ logGamma (e := e) x Y w :=
          ⟨N, nY, nE, hN, hwN, hposE, hτN, hdom, F, hF, hq⟩
        have h1 := hεq q hqΓ
        have h2 := hone q hq
        have h3 : ∑ j, q j * (v j : ℝ) = c := by
          have e1 : ∀ j, (v j : ℝ) = c * ((nE j : ℝ) / N) := fun j => by
            rw [← congrFun hε₃eq j]
            simp only [hε₃def]
            push_cast
            field_simp
          simp_rw [e1]
          calc ∑ j, q j * ((c : ℝ) * ((nE j : ℝ) / N)) = (c : ℝ) * ∑ j, q j * ((nE j : ℝ) / N) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = c := by rw [h2, mul_one]
        have h4 : ∑ j, q j * ε j ≤ ∑ j, q j * (v j : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv1 j).le (hq0 q hqΓ j)
        linarith
  · obtain ⟨K, hK, n, hn⟩ := logPoint_commonDen w (fun j => (hL.2.2.1 j).1.le)
    refine logHalf_vertex_finite ⟨(K * logMu D e).factorial, Nat.factorial_pos _, ?_⟩
    exact hden K hK (fun j => ⟨n j, Rat.cast_injective (α := ℝ) (by push_cast; exact hn j)⟩)

end Gamma

end LargeCharacteristic.Mixed

end
