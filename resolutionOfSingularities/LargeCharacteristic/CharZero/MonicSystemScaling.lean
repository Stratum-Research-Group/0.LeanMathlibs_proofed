import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.CharZero.ReductionLemma

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.CharZero

open LargeCharacteristic.MonicSystem

variable {N : ℕ} {σ k ι : Type*} [Fintype σ] [Field k] [CharZero k]
  (F : MonicSystem (MvPowerSeries σ k) ι)

private theorem monicSystemScaling_bijective {n : ℕ} {k : Type*} [Field k] [CharZero k] [IsSepClosed k]
    (C : Centre (Fin n) (LaurentSeries k)) :
    Function.Bijective (algebraMap (LaurentSeries (scalingSetting 0 k C).k) (scalingSetting 0 k C).K') :=
  Function.bijective_id

private theorem monicSystemScaling_inv_initialSystem_le_fin {n : ℕ} {k : Type*} [Field k] [CharZero k]
    (F : MonicSystem (MvPowerSeries (Fin n) k) ι) [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hn : n ≤ N) (w : Fin n → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hrat : ∀ s, ∃ q : ℚ, w s = q) (hadm : F.Admissible 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g ≤ F.inv g := by
  have := hk.isSepClosed
  obtain ⟨M, d, hM, hd⟩ := scaling_exists_common_denom w hw hrat
  refine le_iInf₂ fun c v => le_iInf fun h => ?_
  have hred := scaling_lift_red (p := 0) F (scalingCentre d v) w hw d M hM hd hadm
  have hadmG := scaling_transport_admissible (p := 0) F w hw d M hM hd hadm h
  rcases CharZero.reduction_alternative g hg hn (scalingSetting 0 k (scalingCentre d v))
      (monicSystemScaling_bijective (scalingCentre d v)) rfl (scalingLift F d M)
      hred.2 _ hadmG with hI | ⟨Xc, -, -, -, ĉ, -, -, ⟨V, -, hVw, hVadm⟩, -⟩
  · rw [hred.1] at hI
    exact hI.le
  · rw [hred.1] at hVadm
    have := inv_le _ g hVadm
    rw [hVw] at this
    exact this

private theorem monicSystemScaling_psi_le_of_isScalingStable [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (_hg : GoodLarge g) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) (d : σ → ℕ) (n : ℕ) (hn : 0 < n)
    (hd : ∀ s, (n : ℝ) * w s = d s) {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (hst : IsScalingStable d n c v) (hadm : (F.initialSystem w).Admissible c v) :
    g.psi w ≤ g.psi v.w ∧
      (g.psi v.w = g.psi w → PairEquiv c v 0 (Centre.standard w hw)) := by
  classical
  have := hk.isSepClosed
  have : Infinite k := scaling_infinite_of_isSepClosed
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hst1 : ∀ t : k, t ≠ 0 → ∀ (a : ℝ), ∀ g ∈ v.ideal a, weightedScale d t g ∈ v.ideal a :=
    fun t ht => (hst t ht).1
  obtain ⟨Z, hZ, π, -, hZv, hZw⟩ := scaling_exists_homogeneous_centre w hw d n hn hd v hst1
  set u : σ → ℝ := w ∘ π with hu
  have hu0 : ∀ s, 0 ≤ u s := fun s => hw (π s)
  have hu1 : ∀ s, u s ≤ 1 := fun s => hopt.1.1 (π s)
  have hv1 : ∀ s, v.w s ≤ 1 := hadm.1

  set c' : ι → MvPowerSeries σ k := fun i => weightedPart (fun s => (d s : ℝ)) (n : ℝ) (c i)
    with hc'
  have hcc' : ∀ i, c i - c' i ∈ v.ideal 1 := fun i =>
    scaling_sub_weightedPart_mem d n v hst1 (fun t ht => (hst t ht).2 i)
  have hc'w : ∀ i, c' i = weightedPart w 1 (c i) := fun i => by
    show weightedPart _ _ (c i) = _
    rw [scaling_weightedPart_nat w d n hn hd, div_self hn'.ne']
  have hc'hom : ∀ i, ScalingHomogeneous w 1 (c' i) := by
    intro i b hb
    rw [hc'w, scaling_coeff_weightedPart] at hb
    split_ifs at hb with h
    · exact h
    · exact absurd rfl hb
  have hc'std : ∀ i, c' i ∈ (Centre.standard (k := k) w hw).ideal 1 := fun i => by
    rw [hc'w]
    exact scaling_weightedPart_mem_standard w hw 1 _
  have hadmF : (F.initialSystem w).Admissible c' v :=
    admissible_of_sub_mem _ hadm fun i => by
      rw [← neg_sub]
      exact (v.ideal 1).neg_mem (hcc' i)
  have hadmf : F.Admissible c' (Centre.standard w hw) :=
    admissible_of_sub_mem F hopt.1 fun i => by
      simpa using hc'std i

  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable Z).1 hZ
  have memφ : ∀ (w' : σ → ℝ) (hw' : ∀ s, 0 ≤ w' s) (a : ℝ) (x : MvPowerSeries σ k),
      x ∈ (⟨Z, w', hZ, hw'⟩ : Centre σ k).ideal a ↔
        ∀ b, MvPowerSeries.coeff b (φ x) ≠ 0 → a ≤ exponentWeight w' b :=
    fun w' hw' a x => Centre.mem_ideal_iff (C := ⟨Z, w', hZ, hw'⟩) (φ := φ) hφ a x
  set A : ι → ℕ → MvPowerSeries σ k := fun i l => (Polynomial.taylor (c' i) (F.f i)).coeff (F.deg - l)
    with hA
  have hAstd : ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → A i l ∈ (Centre.standard (k := k) w hw).ideal l :=
    fun i l hl1 hl => hadmf.2 i l hl1 hl
  have hK1 : ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
      (l : ℝ) ≤ exponentWeight u b := by
    intro i l hl1 hl
    have := hAstd i l hl1 hl
    rw [← hZw l] at this
    exact (memφ u hu0 l _).1 this
  have hK2 : ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
      exponentWeight u b < l + 1 / n → (l : ℝ) ≤ exponentWeight v.w b := by
    intro i l hl1 hl b hb hlt
    set AF := weightedPart w (l : ℝ) (A i l) with hAF
    have hAFv : AF ∈ v.ideal l := by
      have := hadmF.2 i l hl1 hl
      rw [show (F.initialSystem w).deg = F.deg from rfl,
        scaling_taylor_initialSystem_coeff F w (hc'hom i) i hl] at this
      exact this
    rw [← hZv l] at hAFv
    have hΔ : A i l - AF ∈ (Centre.standard (k := k) w hw).ideal ((l : ℝ) + 1 / n) := by
      rw [(Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl)]
      intro β hβ
      have hβ' : MvPowerSeries.coeff β (A i l) - (if exponentWeight w β = l then
          MvPowerSeries.coeff β (A i l) else 0) ≠ 0 := by
        simpa [hAF, scaling_coeff_weightedPart] using hβ
      split_ifs at hβ' with hβl
      · exact absurd (sub_self _) hβ'
      · rw [sub_zero] at hβ'
        have hge : (l : ℝ) ≤ exponentWeight w β :=
          ((Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) _ _).1
            (hAstd i l hl1 hl) β hβ'
        have hW : exponentWeight w β * n = ((∑ s, β s * d s : ℕ) : ℝ) := by
          simp only [exponentWeight, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul, ← hd]
          exact Finset.sum_congr rfl fun s _ => by ring
        have h1 : ((l * n : ℕ) : ℝ) ≤ ((∑ s, β s * d s : ℕ) : ℝ) := by
          rw [← hW]
          push_cast
          nlinarith
        have h2 : ((∑ s, β s * d s : ℕ) : ℝ) ≠ ((l * n : ℕ) : ℝ) := by
          rw [← hW]
          push_cast
          intro h
          apply hβl
          have := mul_right_cancel₀ hn'.ne' h
          exact this
        have h3 : l * n + 1 ≤ ∑ s, β s * d s := by
          have h1' : l * n ≤ ∑ s, β s * d s := by exact_mod_cast h1
          have h2' : ∑ s, β s * d s ≠ l * n := fun h => h2 (by rw [h])
          omega
        have h4 : ((l * n + 1 : ℕ) : ℝ) ≤ exponentWeight w β * n := by
          rw [hW]
          exact_mod_cast h3
        push_cast at h4
        show (l : ℝ) + 1 / n ≤ exponentWeight w β
        have e : (l : ℝ) + 1 / n = ((l : ℝ) * n + 1) / n := by field_simp
        rw [e, div_le_iff₀ hn']
        linarith
    rw [← hZw _] at hΔ
    have hΔ0 : MvPowerSeries.coeff b (φ (A i l - AF)) = 0 := by
      by_contra h
      exact absurd ((memφ u hu0 _ _).1 hΔ b h) (not_le.2 hlt)
    have hAF0 : MvPowerSeries.coeff b (φ AF) ≠ 0 := by
      rw [map_sub, map_sub, sub_eq_zero] at hΔ0
      rwa [← hΔ0]
    exact (memφ v.w v.nonneg l AF).1 hAFv b hAF0

  set t : ℝ := 1 / ((n : ℝ) * F.deg + 1) with ht
  have hdeg0 : (0 : ℝ) ≤ F.deg := Nat.cast_nonneg _
  have hden : (0 : ℝ) < (n : ℝ) * F.deg + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hden]
    nlinarith
  set wt : σ → ℝ := fun s => (1 - t) * u s + t * v.w s with hwt
  have hwt0 : ∀ s, 0 ≤ wt s := fun s => by
    have := hu0 s; have := v.nonneg s
    simp only [hwt]; nlinarith
  have hwt1 : ∀ s, wt s ≤ 1 := fun s => by
    have := hu1 s; have := hv1 s
    simp only [hwt]; nlinarith
  have hewt : ∀ b, exponentWeight wt b = (1 - t) * exponentWeight u b + t * exponentWeight v.w b := by
    intro b
    simp only [exponentWeight, hwt, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hew0 : ∀ (w' : σ → ℝ), (∀ s, 0 ≤ w' s) → ∀ b, 0 ≤ exponentWeight w' b := fun w' hw' b =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hw' s)
  have hKt : ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
      (l : ℝ) ≤ exponentWeight wt b := by
    intro i l hl1 hl b hb
    rw [hewt]
    have h1 := hK1 i l hl1 hl b hb
    by_cases hlt : exponentWeight u b < l + 1 / n
    · have h2 := hK2 i l hl1 hl b hb hlt
      nlinarith
    · push Not at hlt
      have h0 := hew0 v.w v.nonneg b
      have hl' : (l : ℝ) ≤ F.deg := by exact_mod_cast hl
      have key : t * ((l : ℝ) + 1 / n) ≤ 1 / n := by
        rw [ht, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden hn']
        have : (l : ℝ) + 1 / n = ((l : ℝ) * n + 1) / n := by field_simp
        rw [this, div_mul_cancel₀ _ hn'.ne']
        nlinarith
      have : (l : ℝ) ≤ (1 - t) * ((l : ℝ) + 1 / n) := by nlinarith
      nlinarith

  have hadm' : ∀ (w' : σ → ℝ) (hw'0 : ∀ s, 0 ≤ w' s), (∀ s, w' s ≤ 1) →
      (∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
        (l : ℝ) ≤ exponentWeight w' b) →
      g.psi w ≤ g.psi w' := by
    intro w' hw'0 hw'1 hcoef
    have hadmw : F.Admissible c' ⟨Z, w', hZ, hw'0⟩ :=
      ⟨hw'1, fun i l hl1 hl => (memφ w' hw'0 l _).2 (hcoef i l hl1 hl)⟩
    have h := F.inv_le g hadmw
    rw [← hopt.2] at h
    exact (ENNReal.ofReal_le_ofReal_iff (g.psi_nonneg hw'0)).1 h
  have hψu : g.psi u = g.psi w := g.psi_comp_equiv π w
  have hψt : g.psi w ≤ g.psi wt := hadm' wt hwt0 hwt1 hKt
  have hconv : g.psi wt ≤ (1 - t) * g.psi u + t * g.psi v.w := by
    have := (g.psi_convexOn (σ := σ)).2 (Set.mem_univ u) (Set.mem_univ v.w)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    have e : (1 - t) • u + t • v.w = wt := by
      funext s
      simp [hwt, smul_eq_mul]
    rw [e] at this
    simpa [smul_eq_mul] using this
  have hle : g.psi w ≤ g.psi v.w := by
    rw [hψu] at hconv
    nlinarith
  refine ⟨hle, fun heq => ?_⟩

  let EE : Set ((σ →₀ ℕ) × ℕ) := {x | ∃ i, ∃ l : ℕ, 1 ≤ l ∧ l ≤ F.deg ∧ x.2 = l ∧
    MvPowerSeries.coeff x.1 (φ (A i l)) ≠ 0}
  have hmemP : ∀ w', (∀ s, 0 ≤ w' s) → (∀ s, w' s ≤ 1) →
      (∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
        (l : ℝ) ≤ exponentWeight w' b) → w' ∈ gaugePolytope EE := by
    intro w' h0 h1 hc
    refine ⟨fun s => ⟨h0 s, h1 s⟩, ?_⟩
    rintro x ⟨i, l, hl1, hl, hx2, hx⟩
    rw [hx2]
    exact hc i l hl1 hl x.1 hx
  have hPmin : ∀ w' ∈ gaugePolytope EE, g.psi w ≤ g.psi w' := by
    intro w' hw'
    refine hadm' w' (fun s => (hw'.1 s).1) (fun s => (hw'.1 s).2) ?_
    intro i l hl1 hl b hb
    exact hw'.2 (b, l) ⟨i, l, hl1, hl, rfl, hb⟩
  have huP : u ∈ gaugePolytope EE := hmemP u hu0 hu1 hK1
  have hwtP : wt ∈ gaugePolytope EE := hmemP wt hwt0 hwt1 hKt
  have hψwt : g.psi wt = g.psi w := by
    rw [hψu, heq] at hconv
    linarith
  obtain ⟨w0, -, huniq⟩ := g.existsUnique_isMinOn_gaugePolytope hσ
    ⟨F.deg, by
      rintro x ⟨i, l, hl1, hl, hx2, hx⟩
      rw [hx2]
      exact hl⟩ ⟨u, huP⟩
  have hu_eq : u = w0 := huniq u ⟨huP, fun w' hw' => hψu ▸ hPmin w' hw'⟩
  have hwt_eq : wt = w0 := huniq wt ⟨hwtP, fun w' hw' => hψwt ▸ hPmin w' hw'⟩
  have hvw : ∀ s, v.w s = u s := by
    intro s
    have := congrFun (hwt_eq.trans hu_eq.symm) s
    simp only [hwt] at this
    have h' : t * (v.w s - u s) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h | h
    · exact absurd h ht0.ne'
    · linarith
  have hCeq : (⟨Z, v.w, hZ, v.nonneg⟩ : Centre σ k).Equiv ⟨Z, u, hZ, hu0⟩ := fun a =>
    le_antisymm
      (Centre.ideal_mono_of_le ⟨Z, v.w, hZ, v.nonneg⟩ ⟨Z, u, hZ, hu0⟩ rfl (fun s => (hvw s).le) a)
      (Centre.ideal_mono_of_le ⟨Z, u, hZ, hu0⟩ ⟨Z, v.w, hZ, v.nonneg⟩ rfl (fun s => (hvw s).ge) a)
  have hvstd : v.Equiv (Centre.standard w hw) := (hZv.symm.trans hCeq).trans hZw
  refine ⟨hvstd, fun i => ?_⟩
  rw [Pi.zero_apply, sub_zero, ← sub_add_cancel (c i) (c' i)]
  refine (v.ideal 1).add_mem (hcc' i) ?_
  rw [hvstd 1]
  exact hc'std i

private theorem monicSystemScaling_inv_initialSystem_eq_fin {n : ℕ} {k : Type*} [Field k] [CharZero k]
    (F : MonicSystem (MvPowerSeries (Fin n) k) ι) [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hn : Fintype.card (Fin n) ≤ N) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g = F.inv g := by
  have := hk.isSepClosed
  have hn' : n ≤ N := by simpa using hn
  have hrat : ∀ s, ∃ q : ℚ, w s = q := fun s => attain_weights_rational F g hn hopt s
  refine le_antisymm (monicSystemScaling_inv_initialSystem_le_fin F hk g hg hn' w hw hrat hopt.1) ?_
  by_cases htop : (F.initialSystem w).inv g = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨c1, v1, hopt1⟩ := attain_exists_isOptimal (F.initialSystem w) hk g hn htop
  set Fs := F.initialSystem w with hFs
  have h0s : Fs.Admissible 0 (Centre.standard w hw) :=
    scaling_initialSystem_admissible_zero F w hw hopt.1.1
  obtain ⟨M, d, hM, hd⟩ := scaling_exists_common_denom w hw hrat
  have hred := scaling_lift_red (p := 0) Fs (scalingCentre d v1) w hw d M hM hd h0s
  rw [hFs, scaling_initialSystem_idem] at hred
  have hadmG := scaling_transport_admissible (p := 0) Fs w hw d M hM hd h0s hopt1.1
  rcases CharZero.reduction_alternative g hg hn' (scalingSetting 0 k (scalingCentre d v1))
      (monicSystemScaling_bijective (scalingCentre d v1)) rfl (scalingLift Fs d M)
      hred.2 _ hadmG with hI | ⟨Xc, hX, hev, ⟨C', hY, hCw, hE⟩, ĉ, -, hĉ, ⟨V, hVY, hVw, hVadm⟩, -⟩
  · rw [hred.1] at hI
    exact absurd hI (by rw [← hopt1.2]; exact lt_irrefl _)
  · rw [hred.1] at hVadm
    have hstab := scaling_limit_stable (p := 0) d M v1 c1 Xc hX hev C' hY hCw hE ĉ hĉ V hVY hVw
    have hst : IsScalingStable d M (fun i => (scalingSetting 0 k (scalingCentre d v1)).red (ĉ i)) V :=
      fun t ht => hstab t ht
    have hU1 := monicSystemScaling_psi_le_of_isScalingStable F hk g hg hn w hw hopt d M hM hd hst hVadm
    rw [← hopt.2, ← hopt1.2]
    refine ENNReal.ofReal_le_ofReal ?_
    have : V.w = v1.w := hVw
    rw [← this]
    exact hU1.1

private theorem monicSystemScaling_inv_initialSystem_eq [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g = F.inv g := by
  set e := Fintype.equivFin σ
  rw [← scaling_inv_map_ringEquiv g (F.initialSystem w) (MvPowerSeries.renameEquiv k e).toRingEquiv e,
    ← scaling_inv_map_ringEquiv g F (MvPowerSeries.renameEquiv k e).toRingEquiv e,
    scaling_initialSystem_map_rename]
  refine monicSystemScaling_inv_initialSystem_eq_fin _ hk g hg (by simpa using hσ) (w ∘ e.symm) (fun s => hw _)
    ⟨scaling_admissible_rename F e w hw hopt.1, ?_⟩
  rw [scaling_inv_map_ringEquiv g F (MvPowerSeries.renameEquiv k e).toRingEquiv e, ← hopt.2]
  exact congrArg ENNReal.ofReal (g.psi_comp_equiv e.symm w)

private theorem monicSystemScaling_optimal_le_standard_fin {n : ℕ} {k : Type*} [Field k] [CharZero k]
    (F : MonicSystem (MvPowerSeries (Fin n) k) ι) [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hn : Fintype.card (Fin n) ≤ N) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hopt : F.IsOptimal g 0 (Centre.standard w hw))
    {c' : ι → MvPowerSeries (Fin n) k} {v' : Centre (Fin n) k} (h' : F.IsOptimal g c' v') :
    (∀ a, v'.ideal a ≤ (Centre.standard w hw).ideal a) ∧
      ∀ i, c' i ∈ (Centre.standard w hw).ideal 1 := by
  classical
  have := hk.isSepClosed
  have hn' : n ≤ N := by simpa using hn
  have hrat : ∀ s, ∃ q : ℚ, w s = q := fun s => attain_weights_rational F g hn hopt s
  obtain ⟨M, d, hM, hd⟩ := scaling_exists_common_denom w hw hrat
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set S := scalingSetting 0 k (scalingCentre d v') with hS
  have hred := scaling_lift_red (p := 0) F (scalingCentre d v') w hw d M hM hd hopt.1
  have hadmG := scaling_transport_admissible (p := 0) F w hw d M hM hd hopt.1 h'.1
  have hU2 := monicSystemScaling_inv_initialSystem_eq_fin F hk g hg hn w hw hopt
  rcases CharZero.reduction_alternative g hg hn' S (monicSystemScaling_bijective (scalingCentre d v')) rfl
      (scalingLift F d M) hred.2 _ hadmG with
    hI | ⟨Xc, hX, hev, ⟨C', hY, hCw, hE⟩, ĉ, -, hĉ, ⟨V, hVY, hVw, hVadm⟩, -⟩
  · rw [hred.1, hU2] at hI
    exact absurd hI (by rw [← h'.2]; exact lt_irrefl _)
  rw [hred.1] at hVadm
  have hstab := scaling_limit_stable (p := 0) d M v' c' Xc hX hev C' hY hCw hE ĉ hĉ V hVY hVw
  have hst : IsScalingStable d M (fun i => S.red (ĉ i)) V := fun t ht => hstab t ht
  have hU1 := monicSystemScaling_psi_le_of_isScalingStable F hk g hg hn w hw hopt d M hM hd hst hVadm
  have hVw' : V.w = v'.w := hVw
  have hψ : g.psi v'.w = g.psi w := by
    have h1 := h'.2
    rw [← hopt.2] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (g.psi_nonneg v'.nonneg) (g.psi_nonneg hw)).1 h1
  have hVstd := (hU1.2 (by rw [hVw', hψ])).1
  have hFbar : ∀ a, S.Fbar a = (Centre.standard (k := k) w hw).ideal a := fun a =>
    (LimitLemma.Setting.Fbar_eq_of_goodReduction S hX hev C' hY hCw hE V hVY hVw a).trans (hVstd a)
  have hstdmem : ∀ (a : ℝ) (x : MvPowerSeries (Fin n) k),
      x ∈ (Centre.standard (k := k) w hw).ideal a ↔
        ∀ b, MvPowerSeries.coeff b x ≠ 0 → a ≤ exponentWeight w b :=
    fun a x => (Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) a x

  have hlow : ∀ (x : MvPowerSeries (Fin n) k) (j : ℕ) (b₀ : Fin n →₀ ℕ),
      MvPowerSeries.coeff b₀ x ≠ 0 → ∑ s, b₀ s * d s = j →
      (∀ b, MvPowerSeries.coeff b x ≠ 0 → j ≤ ∑ s, b s * d s) →
      x ∈ (Centre.standard (k := k) w hw).ideal ((j : ℝ) / M) ∧
        MvPowerSeries.coeff b₀ (weightedPart w ((j : ℝ) / M) x) ≠ 0 := by
    intro x j b₀ hb₀ hj hmin
    refine ⟨(hstdmem _ x).2 fun b hb => ?_, ?_⟩
    · rw [scaling_exponentWeight_eq_div w d M hM hd]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmin b hb) hM'.le
    · rw [scaling_coeff_weightedPart, scaling_exponentWeight_eq_div w d M hM hd, hj, if_pos rfl]
      exact hb₀
  refine ⟨fun a x hx => ?_, fun i => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    obtain ⟨j, b₀, hb₀, hj, hmin⟩ := scaling_exists_min_degree d hx0
    obtain ⟨hxj, hcoef⟩ := hlow x j b₀ hb₀ hj hmin
    obtain ⟨hio, hrd⟩ := scaling_liftCoeff_io_red (p := 0) (scalingCentre d v') w hw d M hM hd j hxj
    have hL : scalingLiftCoeff d j x ∈ S.idealL a := by
      show S.io _ ∈ S.centre.ideal a
      rw [hio]
      exact Ideal.mul_mem_left _ _ (scaling_si_mem_ideal d v' hx)
    have hF : weightedPart w ((j : ℝ) / M) x ∈ (Centre.standard (k := k) w hw).ideal a := by
      rw [← hFbar, ← hrd]
      exact Ideal.mem_map_of_mem _ hL
    have haj : a ≤ (j : ℝ) / M := by
      have := (hstdmem a _).1 hF b₀ hcoef
      rwa [scaling_exponentWeight_eq_div w d M hM hd, hj] at this
    exact Centre.ideal_antitone _ haj hxj
  · by_cases hx0 : c' i = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    obtain ⟨j, b₀, hb₀, hj, hmin⟩ := scaling_exists_min_degree d hx0
    obtain ⟨hxj, hcoef⟩ := hlow (c' i) j b₀ hb₀ hj hmin
    by_cases hjM : M ≤ j
    · refine Centre.ideal_antitone _ ?_ hxj
      rw [le_div_iff₀ hM', one_mul]
      exact_mod_cast hjM
    push Not at hjM
    obtain ⟨hio, hrd⟩ := scaling_liftCoeff_io_red (p := 0) (scalingCentre d v') w hw d M hM hd j hxj
    set z : S.Lam := MvPowerSeries.C (PowerSeries.X ^ (M - j)) * ĉ i - scalingLiftCoeff d j (c' i)
    have hlam : scalingUnif k ≠ 0 := by simp [scalingUnif]
    have hio' : S.io (scalingLiftCoeff d j (c' i)) =
        MvPowerSeries.C ((scalingUnif k ^ j)⁻¹) * scalingSi d (scalingEmb (c' i)) := hio
    have hioC : S.io (MvPowerSeries.C (PowerSeries.X ^ (M - j))) =
        MvPowerSeries.C (scalingUnif k ^ (M - j)) := by
      show (scalingSetting 0 k (scalingCentre d v')).io (MvPowerSeries.C (PowerSeries.X ^ (M - j))) = _
      rw [scaling_io_eq, MvPowerSeries.map_C, map_pow, ← scaling_unif_eq]
    have hz : z ∈ S.idealL 1 := by
      show S.io z ∈ S.centre.ideal 1
      have e1 : S.io z = MvPowerSeries.C (scalingUnif k ^ (M - j)) * (S.io (ĉ i) -
          MvPowerSeries.C ((scalingUnif k ^ M)⁻¹) * scalingSi d (scalingEmb (c' i))) := by
        show S.io (MvPowerSeries.C (PowerSeries.X ^ (M - j)) * ĉ i - scalingLiftCoeff d j (c' i)) = _
        rw [map_sub, map_mul, hioC, hio', mul_sub, ← mul_assoc, ← map_mul]
        congr 2
        have hpow : scalingUnif k ^ M = scalingUnif k ^ (M - j) * scalingUnif k ^ j := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hlam), one_mul]
      rw [e1]
      exact Ideal.mul_mem_left _ _ (hĉ i)
    have hrd' : S.red (scalingLiftCoeff d j (c' i)) = weightedPart w ((j : ℝ) / M) (c' i) := hrd
    have hrz : S.red z = -weightedPart w ((j : ℝ) / M) (c' i) := by
      show S.red (MvPowerSeries.C (PowerSeries.X ^ (M - j)) * ĉ i - scalingLiftCoeff d j (c' i)) = _
      rw [map_sub, map_mul, hrd']
      have : S.red (MvPowerSeries.C (PowerSeries.X ^ (M - j))) = 0 := by
        show MvPowerSeries.map _ (MvPowerSeries.C _) = 0
        rw [MvPowerSeries.map_C, map_pow, PowerSeries.constantCoeff_X,
          zero_pow (by omega), map_zero]
      rw [this, zero_mul, zero_sub]
    have hF : weightedPart w ((j : ℝ) / M) (c' i) ∈ (Centre.standard (k := k) w hw).ideal 1 := by
      have hF' : S.red z ∈ S.Fbar 1 := Ideal.mem_map_of_mem S.red hz
      rw [hrz, hFbar] at hF'
      exact (Ideal.neg_mem_iff _).1 hF'
    have := (hstdmem 1 _).1 hF b₀ hcoef
    rw [scaling_exponentWeight_eq_div w d M hM hd, hj, le_div_iff₀ hM', one_mul] at this
    exact absurd this (not_le.2 (by exact_mod_cast hjM))

private theorem monicSystemScaling_optimal_le (F : MonicSystem (MvPowerSeries σ k) ι) [NeZero N] [Finite ι]
    (hk : IsSaturatedField k) (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N)
    {c c' : ι → MvPowerSeries σ k} {v v' : Centre σ k}
    (h : F.IsOptimal g c v) (h' : F.IsOptimal g c' v') :
    (∀ a, v'.ideal a ≤ v.ideal a) ∧ ∀ i, c' i - c i ∈ v.ideal 1 := by
  classical
  set G := scalingTranslate F c
  have hG0 : G.IsOptimal g 0 v :=
    ⟨(scaling_translate_admissible_iff F c 0 v).2 (by simpa using h.1),
      by rw [scaling_translate_inv]; exact h.2⟩
  have hG1 : G.IsOptimal g (fun i => c' i - c i) v' :=
    ⟨(scaling_translate_admissible_iff F c _ v').2 (by simpa using h'.1),
      by rw [scaling_translate_inv]; exact h'.2⟩
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable v.Y).1 v.isParameters
  set e := Fintype.equivFin σ
  set α : MvPowerSeries σ k ≃+* MvPowerSeries (Fin (Fintype.card σ)) k :=
    φ.toRingEquiv.trans (MvPowerSeries.renameEquiv k e).toRingEquiv with hα
  obtain ⟨v0, hY0, hw0, hI0, hadm0⟩ := transport_admissible_ringEquiv G α e hG0.1
  have hv0 : v0 = Centre.standard (v.w ∘ e.symm) fun s => v.nonneg _ := by
    refine scaling_centre_eq ?_ hw0
    rw [hY0]
    funext s
    show MvPowerSeries.rename e (φ (v.Y (e.symm s))) = MvPowerSeries.X s
    rw [hφ, MvPowerSeries.rename_X, Equiv.apply_symm_apply]
  have hinv : (G.map α.toRingHom).inv g = G.inv g := scaling_inv_map_ringEquiv g G α e
  have hG0' : (G.map α.toRingHom).IsOptimal g 0 (Centre.standard (v.w ∘ e.symm) fun s => v.nonneg _) := by
    refine ⟨?_, ?_⟩
    · rw [← hv0]
      convert hadm0 using 1
      funext i
      simp
    · rw [hinv, ← hG0.2]
      exact congrArg ENNReal.ofReal (g.psi_comp_equiv e.symm v.w)
  obtain ⟨v1, -, hw1, hI1, hadm1⟩ := transport_admissible_ringEquiv G α e hG1.1
  have hG1' : (G.map α.toRingHom).IsOptimal g (fun i => α (c' i - c i)) v1 := by
    refine ⟨hadm1, ?_⟩
    rw [hinv, ← hG1.2, hw1]
    exact congrArg ENNReal.ofReal (g.psi_comp_equiv e.symm v'.w)
  obtain ⟨hA1, hA2⟩ := monicSystemScaling_optimal_le_standard_fin (G.map α.toRingHom) hk g hg
    (by simpa using hσ) (v.w ∘ e.symm) (fun s => v.nonneg _) hG0' hG1'
  have hback : ∀ (a : ℝ) (x : MvPowerSeries σ k),
      α x ∈ (Centre.standard (k := k) (v.w ∘ e.symm) fun s => v.nonneg _).ideal a → x ∈ v.ideal a := by
    intro a x hx
    rw [← hv0, hI0] at hx
    rw [← Ideal.comap_map_of_bijective α.toRingHom α.bijective (I := v.ideal a)]
    exact hx
  refine ⟨fun a x hx => hback a x (hA1 a ?_), fun i => hback 1 _ (hA2 i)⟩
  rw [hI1]
  exact Ideal.mem_map_of_mem _ hx

theorem MonicSystem.scaling_isOptimal_unique [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N)
    {c c' : ι → MvPowerSeries σ k} {v v' : Centre σ k}
    (h : F.IsOptimal g c v) (h' : F.IsOptimal g c' v') : MonicSystem.PairEquiv c v c' v' := by
  obtain ⟨h1, h2⟩ := monicSystemScaling_optimal_le F hk g hg hσ h h'
  obtain ⟨h3, -⟩ := monicSystemScaling_optimal_le F hk g hg hσ h' h
  refine ⟨fun a => le_antisymm (h3 a) (h1 a), fun i => ?_⟩
  rw [← neg_sub]
  exact (v.ideal 1).neg_mem (h2 i)

theorem MonicSystem.scaling_inv_le_inv_extendVar [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ + 1 ≤ N) :
    F.inv g ≤ (F.map (LargeCharacteristic.extendVar σ k).toRingHom).inv g := by
  exact LargeCharacteristic.MonicSystem.scaling_inv_le_inv_extendVar_of_unique F hk g hσ
    (fun h h' => MonicSystem.scaling_isOptimal_unique _ hk g hg
      (by simpa only [Fintype.card_option] using hσ) h h')

theorem MonicSystem.scaling_initialSystem_isOptimal [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).IsOptimal g 0 (Centre.standard w hw) := by
  refine ⟨scaling_initialSystem_admissible_zero F w hw hopt.1.1, ?_⟩
  rw [monicSystemScaling_inv_initialSystem_eq F hk g hg hσ w hw hopt]
  exact hopt.2

theorem MonicSystem.scaling_inv_initialSystem_eq [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g = F.inv g := by
  exact monicSystemScaling_inv_initialSystem_eq F hk g hg hσ w hw hopt

end LargeCharacteristic.CharZero

end
