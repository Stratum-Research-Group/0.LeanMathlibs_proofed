import LargeCharacteristic.Invariant.ReductionLemma
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.LimitLemma

noncomputable section

universe u

open MvPowerSeries LargeCharacteristic.LimitLemma
open scoped ENNReal

namespace LargeCharacteristic.CharZero

variable {n N : ℕ} {ι : Type*}

section Translation

open Polynomial

private theorem charZeroReduction_coeff_taylor_sub_one {R : Type*} [CommRing R] {P : R[X]}
    (hP : P.Monic) {μ : ℕ} (hdeg : P.natDegree = μ) (hμ : 0 < μ) (r : R) :
    (taylor r P).coeff (μ - 1) = P.coeff (μ - 1) + μ * r := by
  have hQdeg : (P - Polynomial.X ^ μ).natDegree ≤ μ - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    rw [coeff_sub, Polynomial.coeff_X_pow]
    rcases (show μ ≤ M by omega).eq_or_lt with h | h
    · rw [if_pos h.symm, ← h, ← hdeg, coeff_natDegree, hP.leadingCoeff, sub_self]
    · rw [if_neg h.ne', coeff_eq_zero_of_natDegree_lt (hdeg ▸ h), sub_zero]
  have hT : (taylor r (P - Polynomial.X ^ μ)).coeff (μ - 1) = (P - Polynomial.X ^ μ).coeff (μ - 1) := by
    rcases hQdeg.eq_or_lt with h | h
    · rw [← h, coeff_taylor_natDegree, leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt h,
        coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  have hX : (taylor r (Polynomial.X ^ μ : R[X])).coeff (μ - 1) = μ * r := by
    rw [taylor_apply, X_pow_comp, coeff_X_add_C_pow, show μ - (μ - 1) = 1 by omega, pow_one,
      Nat.choose_symm (show 1 ≤ μ by omega), Nat.choose_one_right, mul_comm]
  have hP' : P = Polynomial.X ^ μ + (P - Polynomial.X ^ μ) := by ring
  conv_lhs => rw [hP']
  rw [map_add, coeff_add, hX, hT, coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), sub_zero, add_comm]

variable {p : ℕ}

private theorem charZeroReduction_res_eq_zero (S : Setting.{u} p n) (g : S.Lam)
    (hg : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → reductionW0_ev S g * y ≠ 1) :
    reductionW0_res S g = 0 := by
  let _ := reductionW0_isLocalRing S
  have h1 := reductionW0_ev_sub_mem S g
  have h2 : (⟨reductionW0_ev S g, reductionW0_ev_isIntegral S g⟩ :
      integralClosure (PowerSeries S.k) S.K') ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    exact hg v v.2 (congrArg Subtype.val hv)
  have h3 := Ideal.sub_mem _ h2 h1
  rw [sub_sub_cancel] at h3
  by_contra hne
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h3
  exact h3 ((isUnit_iff_ne_zero.2 hne).map _)

private theorem charZeroReduction_ev_eq_zero (S : Setting.{u} p n) {g : S.Lam} {a : ℝ} (ha : 0 < a)
    (hg : S.io g ∈ S.centre.ideal a) : reductionW0_ev S g = 0 :=
  mem_seriesMaximalIdeal.1 (S.centre.ideal_le_seriesMaximalIdeal ha hg)

private theorem charZeroReduction_const_nonunit (S : Setting.{u} p n) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (y : S.K')
    (hy : IsIntegral (PowerSeries S.k) y) :
    MvPowerSeries.constantCoeff (c i) * y ≠ 1 := by
  intro h1
  have hQ := reductionConst_map_eq_pow S.centre ((F.map S.io).monic i)
    ((F.map S.io).natDegree_eq i) (c i) (fun l h1 h2 => hadm.2 i l h1 h2)
  set a₀ := (F.f i).coeff 0
  have hev : S.ev a₀ = (-MvPowerSeries.constantCoeff (c i)) ^ F.deg := by
    have := congrArg (fun P : S.K'[X] => P.coeff 0) hQ
    simp only [Polynomial.coeff_map, MonicSystem.map_f, MonicSystem.map_deg] at this
    rw [Setting.ev, this, coeff_zero_eq_eval_zero]
    simp
  have hred : PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff a₀) = 0 := by
    have := congrArg (fun P : S.k[X] => P.coeff 0) (hW i)
    simp only [Polynomial.coeff_map, MonicSystem.map_f, Polynomial.coeff_X_pow, MonicSystem.map_deg,
      if_neg F.deg_pos.ne] at this
    simpa [Setting.red, a₀] using this
  refine reductionConst_ev_nonunit S a₀ hred ((-y) ^ F.deg) (hy.neg.pow _) ?_
  rw [hev, ← mul_pow, neg_mul_neg, h1, one_pow]

end Translation

section Hat

open Polynomial

private theorem charZeroReduction_isUnit_natCast (S : Setting.{u} 0 n) {μ : ℕ} (hμ : 0 < μ) :
    IsUnit (μ : S.Lam) := by
  have : CharZero S.k := CharP.charP_to_charZero S.k
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_natCast, PowerSeries.isUnit_iff_constantCoeff,
    map_natCast]
  exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hμ.ne')

private def charZeroReduction_hat (S : Setting.{u} 0 n) (F : MonicSystem S.Lam ι) (i : ι) : S.Lam :=
  -((charZeroReduction_isUnit_natCast S F.deg_pos).unit⁻¹ * (F.f i).coeff (F.deg - 1))

private theorem charZeroReduction_hat_sub_mem (S : Setting.{u} 0 n) (F : MonicSystem S.Lam ι)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (i : ι) :
    S.io (charZeroReduction_hat S F i) - c i ∈ S.centre.ideal 1 := by
  have hU := charZeroReduction_isUnit_natCast S F.deg_pos
  have h1 := hadm.2 i 1 le_rfl F.deg_pos
  simp only [MonicSystem.map_f, MonicSystem.map_deg, Nat.cast_one] at h1
  rw [charZeroReduction_coeff_taylor_sub_one ((F.monic i).map _)
    (by rw [(F.monic i).natDegree_map, F.natDegree_eq]) F.deg_pos, Polynomial.coeff_map] at h1
  have hu : S.io (↑hU.unit⁻¹ : S.Lam) * (F.deg : S.BB) = 1 := by
    rw [← map_natCast S.io F.deg, ← map_mul, hU.val_inv_mul, map_one]
  have hhat : S.io (charZeroReduction_hat S F i) =
      -(S.io (↑hU.unit⁻¹ : S.Lam) * S.io ((F.f i).coeff (F.deg - 1))) := by
    rw [charZeroReduction_hat, map_neg, map_mul]
  have heq : S.io (charZeroReduction_hat S F i) - c i =
      -(S.io (↑hU.unit⁻¹ : S.Lam) * (S.io ((F.f i).coeff (F.deg - 1)) + (F.deg : S.BB) * c i)) := by
    rw [hhat]
    linear_combination (c i) * hu
  rw [heq]
  exact neg_mem (Ideal.mul_mem_left _ _ h1)

private theorem charZeroReduction_hat_res (S : Setting.{u} 0 n) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) :
    PowerSeries.constantCoeff (R := S.k)
      (MvPowerSeries.constantCoeff (charZeroReduction_hat S F i)) = 0 := by
  have hmem := charZeroReduction_hat_sub_mem S F c hadm i
  have hev : reductionW0_ev S (charZeroReduction_hat S F i) = MvPowerSeries.constantCoeff (c i) := by
    have h0 := mem_seriesMaximalIdeal.1 (S.centre.ideal_le_seriesMaximalIdeal one_pos hmem)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have key : reductionW0_res S (charZeroReduction_hat S F i) = 0 :=
    charZeroReduction_res_eq_zero S _ fun y hy => by
      rw [hev]
      exact charZeroReduction_const_nonunit S F hW c hadm i y hy
  exact key

end Hat

theorem reduction_eq_pow_mod_maximalIdeal (S : Setting.{u} 0 n)
    (hK : Function.Bijective (algebraMap (LaurentSeries S.k) S.K')) (hxi : S.xi = 0) (F : MonicSystem S.Lam ι)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (i : ι) :
    ∃ cbar : S.k, (F.f i).map ((PowerSeries.constantCoeff (R := S.k)).comp
      (MvPowerSeries.constantCoeff (σ := Fin n) (R := PowerSeries S.k))) =
        (Polynomial.X - Polynomial.C cbar) ^ F.deg := by
  classical
  set ĉ : ι → S.Lam := fun j => charZeroReduction_hat S F j
  have hĉ : ∀ j, S.io (ĉ j) - c j ∈ S.centre.ideal 1 := fun j =>
    charZeroReduction_hat_sub_mem S F c hadm j
  have hF : F.f i = Polynomial.taylor (-ĉ i) (Polynomial.taylor (ĉ i) (F.f i)) := by
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  have hh : (Polynomial.taylor (ĉ i) (F.f i)).map (reductionW0_res S) = Polynomial.X ^ F.deg := by
    ext m
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy m F.deg with hm | hm | hm
    · rw [if_neg hm.ne]
      have hl := MonicSystem.translationAdmissible_coeff_mem_idealL S F c hadm ĉ hĉ i (F.deg - m)
        (by omega) (by omega)
      rw [show F.deg - (F.deg - m) = m by omega] at hl
      refine charZeroReduction_res_eq_zero S _ fun y _ => ?_
      rw [charZeroReduction_ev_eq_zero S (a := ((F.deg - m : ℕ) : ℝ))
        (Nat.cast_pos.2 (by omega)) (Ideal.mem_comap.1 hl), zero_mul]
      exact zero_ne_one
    · rw [if_pos hm, hm, ← F.natDegree_eq i, Polynomial.coeff_taylor_natDegree,
        (F.monic i).leadingCoeff, map_one]
    · rw [if_neg hm.ne', Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rwa [Polynomial.natDegree_taylor, F.natDegree_eq]), map_zero]
  refine ⟨reductionW0_res S (ĉ i), ?_⟩
  change (F.f i).map (reductionW0_res S) = _
  rw [hF, ← MonicSystem.translationAdmissible_taylor_map, hh, Polynomial.taylor_apply,
    Polynomial.X_pow_comp, map_neg, Polynomial.C_neg, ← sub_eq_add_neg]

section GoodReduction

variable {m : ℕ}

private theorem charZeroReduction_filled_io (S : Setting.{u} 0 n) (d : ℝ) :
    (S.filled d).io = S.io := by
  have h := S.io_isExpansion
  exact (S.filled d).isExpansion_eq (S.filled d).io_isExpansion
    ⟨h.apply_C, h.apply_X, h.isIntegral_coeff⟩

private theorem charZeroReduction_filled_pos (S : Setting.{u} 0 n) {d : ℝ} (hd : 0 < d) (s : Fin n) :
    0 < (S.filled d).centre.w s := by
  show 0 < S.filledWeights d s
  unfold Setting.filledWeights
  split_ifs with h
  · exact lt_max_of_lt_left hd
  · exact lt_of_le_of_ne (S.centre.nonneg s) (Ne.symm h)

private theorem charZeroReduction_filled_le_one (S : Setting.{u} 0 n) (hw1 : ∀ s, S.centre.w s ≤ 1)
    {d : ℝ} (hd : d ≤ 1) (s : Fin n) : (S.filled d).centre.w s ≤ 1 := by
  show S.filledWeights d s ≤ 1
  unfold Setting.filledWeights
  split_ifs with h
  · exact max_le hd zero_le_one
  · exact hw1 s

private theorem charZeroReduction_le_filled (S : Setting.{u} 0 n) (d : ℝ) (s : Fin n) :
    S.centre.w s ≤ (S.filled d).centre.w s := by
  show S.centre.w s ≤ S.filledWeights d s
  unfold Setting.filledWeights
  split_ifs with h
  · rw [h]; exact le_max_right _ _
  · exact le_rfl

private theorem charZeroReduction_tendsto_filled (S : Setting.{u} 0 n) (d : ℕ → ℝ)
    (hd0 : Filter.Tendsto d Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j => S.filledWeights (d j)) Filter.atTop (nhds S.centre.w) := by
  rw [tendsto_pi_nhds]
  intro s
  unfold Setting.filledWeights
  by_cases h : S.centre.w s = 0
  · simp only [h, if_true]
    have := ((continuous_id.max (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))).tendsto
      (0 : ℝ)).comp hd0
    simpa [Function.comp_def] using this
  · simp only [h, if_false]
    exact tendsto_const_nhds

private theorem charZeroReduction_le_ubar {p : ℕ} (S : Setting.{u} p n) {h : S.Ser} {a : ℝ}
    (ha : 0 ≤ a) (hh : h ∈ S.Fbar a) : ENNReal.ofReal a ≤ S.ubar h := by
  rw [ENNReal.ofReal_eq_coe_nnreal ha]
  exact le_iSup₂ (f := fun (b : NNReal) (_ : h ∈ S.Fbar b) => (b : ℝ≥0∞)) ⟨a, ha⟩ hh

private theorem charZeroReduction_goodLarge_trunc [NeZero N] (g : Gauge N) (hg : GoodLarge g)
    (hmN : m + 1 ≤ N) : GoodLarge (reductionCapped_truncGauge g hmN) := by
  obtain ⟨p₀, hp₀⟩ := hg
  refine ⟨max p₀ ⌈20 * (reductionCapped_truncGauge g hmN).first /
      (gaugeKappa (m + 1) * (reductionCapped_truncGauge g hmN).last)⌉₊, fun p hp => ⟨?_, ?_⟩⟩
  · exact g.conditionG_castLE hmN p (hp₀ p (le_of_max_le_left hp)).1
  · exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_of_max_le_right hp))

private theorem charZeroReduction_core [NeZero N] (g : Gauge N) (hg : GoodLarge g) (hmN : m + 1 ≤ N)
    (T : Setting.{u} 0 (m + 1))
    (hK : Function.Bijective (algebraMap (LaurentSeries T.k) T.K')) (hxi : T.xi = 0)
    (hw : ∀ s, 0 < T.centre.w s) (hw1 : ∀ s, T.centre.w s ≤ 1)
    (F : MonicSystem T.Lam ι) (c : ι → T.BB) (hadm : (F.map T.io).Admissible c T.centre)
    {ψ₀ : ℝ} (hψ₀ : ENNReal.ofReal ψ₀ ≤ (F.map T.red).inv g) :
    ∃ Y : Fin (m + 1) → T.Ser, IsParameters Y ∧ 0 ≤ T.defect Y ∧
      T.defect Y * (gaugeKappa (m + 1) * (reductionCapped_truncGauge g hmN).c (Fin.last m)) ≤
        g.psi T.centre.w - ψ₀ := by
  obtain ⟨V, β, hβ, hdom, hVw, hpsi⟩ :=
    limitLemma (reductionCapped_truncGauge g hmN) (charZeroReduction_goodLarge_trunc g hg hmN) T hK
      hxi hw (F.deg : ℝ)
  have hĉ : ∀ i, T.io (charZeroReduction_hat T F i) - c i ∈ T.centre.ideal 1 := fun i =>
    charZeroReduction_hat_sub_mem T F c hadm i
  have hVw1 : ∀ s, V.w s ≤ 1 := fun s => (hVw s).2.trans (ciSup_le hw1)
  have hA : (F.map T.red).Admissible (fun i => T.red (charZeroReduction_hat T F i)) V := by
    refine ⟨hVw1, fun i l hl1 hl => ?_⟩
    simp only [MonicSystem.map_f, MonicSystem.map_deg] at hl ⊢
    rw [MonicSystem.translationAdmissible_taylor_map, Polynomial.coeff_map]
    have hmem := MonicSystem.translationAdmissible_coeff_mem_idealL T F c hadm
      (fun i => charZeroReduction_hat T F i) hĉ i l hl1 hl
    exact hdom l (Nat.cast_nonneg l) (by exact_mod_cast hl) (Ideal.mem_map_of_mem _ hmem)
  have hψ : ψ₀ ≤ g.psi V.w := by
    have h1 := hψ₀.trans ((F.map T.red).inv_le g hA)
    exact (ENNReal.ofReal_le_ofReal_iff (g.psi_nonneg fun s => V.nonneg s)).1 h1
  rw [reductionCapped_psi_trunc g hmN V.nonneg, reductionCapped_psi_trunc g hmN T.centre.nonneg]
    at hpsi
  have hY0 : ∀ i, V.Y i ≠ 0 := fun i h0 =>
    V.isParameters.linearIndependent.ne_zero i (by rw [h0]; funext t; simp [linearPart])
  have hβu : ∀ i, β i ≤ (T.ubar (V.Y i)).toReal := fun i =>
    (ENNReal.ofReal_le_iff_le_toReal (T.ubar_ne_top (hY0 i))).1
      (charZeroReduction_le_ubar T (hβ i).1 (hβ i).2)
  have hdef : T.defect V.Y ≤ ∑ i, T.centre.w i - ∑ i, β i := by
    unfold Setting.defect
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hβu i]
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
  have hΔ0 : 0 ≤ T.defect V.Y := (Setting.genericChange_ubar_le_fine T hw V φ hφ 0 0 0).2
  have hKpos : 0 < gaugeKappa (m + 1) * (reductionCapped_truncGauge g hmN).c (Fin.last m) :=
    mul_pos (gaugeKappa_pos _) ((reductionCapped_truncGauge g hmN).pos _)
  refine ⟨V.Y, V.isParameters, hΔ0, ?_⟩
  have h2 := mul_le_mul_of_nonneg_right hdef hKpos.le
  nlinarith

private theorem charZeroReduction_step [NeZero N] (g : Gauge N) (hg : GoodLarge g) (hmN : m + 1 ≤ N)
    (S : Setting.{u} 0 (m + 1))
    (hK : Function.Bijective (algebraMap (LaurentSeries S.k) S.K')) (hxi : S.xi = 0)
    (F : MonicSystem S.Lam ι) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (hnot : ¬ (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)) {d : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) :
    ∃ Y : Fin (m + 1) → S.Ser, IsParameters Y ∧ 0 ≤ (S.filled d).defect Y ∧
      (S.filled d).defect Y ≤ (g.psi (S.filledWeights d) - g.psi S.centre.w) /
        (gaugeKappa (m + 1) * (reductionCapped_truncGauge g hmN).c (Fin.last m)) := by
  have hadm' : (F.map (S.filled d).io).Admissible c (S.filled d).centre := by
    rw [charZeroReduction_filled_io]
    exact MonicSystem.admissible_of_weight_le (F.map S.io) hadm rfl
      (charZeroReduction_le_filled S d) (charZeroReduction_filled_le_one S hadm.1 hd1)
  obtain ⟨Y, hY, hΔ0, hΔ⟩ := charZeroReduction_core g hg hmN (S.filled d) hK hxi
    (charZeroReduction_filled_pos S hd) (charZeroReduction_filled_le_one S hadm.1 hd1) F c hadm'
    (not_lt.1 hnot)
  have hKpos : 0 < gaugeKappa (m + 1) * (reductionCapped_truncGauge g hmN).c (Fin.last m) :=
    mul_pos (gaugeKappa_pos _) ((reductionCapped_truncGauge g hmN).pos _)
  exact ⟨Y, hY, hΔ0, (le_div_iff₀ hKpos).2 hΔ⟩

private theorem charZeroReduction_hasGoodReduction [NeZero N] (g : Gauge N) (hg : GoodLarge g)
    (hmN : m + 1 ≤ N) (S : Setting.{u} 0 (m + 1))
    (hK : Function.Bijective (algebraMap (LaurentSeries S.k) S.K')) (hxi : S.xi = 0)
    (F : MonicSystem S.Lam ι) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (hnot : ¬ (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)) : S.HasGoodReduction := by
  have hseq : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 := fun j => by
    have h : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h⟩
  have key := fun j : ℕ => charZeroReduction_step g hg hmN S hK hxi F c hadm hnot
    (hseq j).1 (hseq j).2
  choose Y hY hV0 hV1 using key
  refine S.hasGoodReduction_of_tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) Y
    (fun j => (hseq j).1) tendsto_one_div_add_atTop_nhds_zero_nat hY ?_
  have h1 := (g.psi_continuous.tendsto S.centre.w).comp
    (charZeroReduction_tendsto_filled S _ tendsto_one_div_add_atTop_nhds_zero_nat)
  have h2 := (h1.sub_const (g.psi S.centre.w)).div_const
    (gaugeKappa (m + 1) * (reductionCapped_truncGauge g hmN).c (Fin.last m))
  simp only [sub_self, zero_div] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hV0 hV1

end GoodReduction

theorem reduction_alternative [NeZero N] [Finite ι] (g : Gauge N) (hg : GoodLarge g) (hn : n ≤ N)
    (S : Setting.{u} 0 n)
    (hK : Function.Bijective (algebraMap (LaurentSeries S.k) S.K')) (hxi : S.xi = 0) (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) :
    (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w) ∨
      ∃ Xc : Fin n → S.Lam, S.IsCoordinates Xc ∧ (∀ s, 0 < S.centre.w s → S.ev (Xc s) = 0) ∧
        (∃ C' : Centre (Fin n) S.K', C'.Y = S.recentred Xc ∧ C'.w = S.centre.w ∧
          S.centre.Equiv C') ∧
        ∃ ĉ : ι → S.Lam,
          (∀ i, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff (ĉ i)) = 0) ∧
          (∀ i, S.io (ĉ i) - c i ∈ S.centre.ideal 1) ∧
          (∃ V : Centre (Fin n) S.k, V.Y = (fun s => S.red (Xc s)) ∧ V.w = S.centre.w ∧
            (F.map S.red).Admissible (fun i => S.red (ĉ i)) V) ∧
          ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg →
            (Polynomial.taylor (ĉ i) (F.f i)).coeff (F.deg - l) ∈
              Ideal.span {h | ∃ b : Fin n →₀ ℕ, (l : ℝ) ≤ exponentWeight S.centre.w b ∧
                ∏ s, Xc s ^ b s = h} := by
  by_cases hinv : (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)
  · exact Or.inl hinv
  right
  have hGR : S.HasGoodReduction := by
    rcases n with _ | m
    · exact ⟨Fin.elim0, ⟨fun s => s.elim0, linearIndependent_empty_type⟩, fun s => s.elim0,
        S.centre, funext fun s => s.elim0, rfl, Centre.Equiv.refl _⟩
    · exact charZeroReduction_hasGoodReduction g hg hn S hK hxi F c hadm hinv
  obtain ⟨Xc, hX, hev, C', hY, hw', hE⟩ := hGR
  have hĉ0 := fun i => charZeroReduction_hat_res S F hW c hadm i
  have hĉ := fun i => charZeroReduction_hat_sub_mem S F c hadm i
  obtain ⟨hV, hco⟩ := MonicSystem.translationAdmissible_of_goodReduction S F c hadm Xc hX hev C' hY
    hw' hE (fun i => charZeroReduction_hat S F i) hĉ0 hĉ
  exact ⟨Xc, hX, hev, ⟨C', hY, hw', hE⟩, fun i => charZeroReduction_hat S F i, hĉ0, hĉ, hV, hco⟩

end LargeCharacteristic.CharZero

end
