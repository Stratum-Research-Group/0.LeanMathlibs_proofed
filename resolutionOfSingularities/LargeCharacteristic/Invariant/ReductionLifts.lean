import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.LimitLemma.GoodReduction
import LargeCharacteristic.LimitLemma.Projection
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.ExpansionMap
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.Invariant.ExpansionChevalley
import LargeCharacteristic.Invariant.WeierstrassOrderOne
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma MvPowerSeries
open scoped ENNReal

universe u

variable {p m : ℕ} [Fact p.Prime] {ι : Type*}

theorem reductionLifts_constantCoeff_equiv {σ K : Type*} [Field K]
    (ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K) {x : MvPowerSeries σ K}
    (hx : constantCoeff x = 0) : constantCoeff (ψ x) = 0 := by
  by_contra h
  have hu : IsUnit (ψ x) := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)
  have hu' : IsUnit x := (isUnit_map_iff ψ x).1 hu
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hx] at hu'
  exact not_isUnit_zero hu'

theorem reductionLifts_centre_approx {σ K : Type*} [Fintype σ] [Field K] (C : Centre σ K)
    (d : ℕ → ℝ) (hd : ∀ j, 0 < d j) (hd0 : Filter.Tendsto d Filter.atTop (nhds 0))
    (Cd : ℕ → Centre σ K) (hY : ∀ j, (Cd j).Y = C.Y)
    (hw : ∀ j s, (Cd j).w s = if C.w s = 0 then d j else C.w s)
    (g : ℕ → MvPowerSeries σ K) (lb : ℕ → ℝ) (hlb : Filter.Tendsto lb Filter.atTop (nhds 1))
    (hg : ∀ j, ENNReal.ofReal (lb j) ≤ (Cd j).value (g j)) (M : ℕ) :
    ∃ j, g j ∈ C.ideal 1 ⊔ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ M := by
  classical
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  have hfin : (Set.range (exponentWeight C.w) ∩ Set.Iio 1).Finite :=
    (Centre.finite_exponentWeight_le C.w C.nonneg 1).subset
      (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ b : σ →₀ ℕ, exponentWeight C.w b < 1 →
      exponentWeight C.w b ≤ 1 - γ := by
    rcases (Set.range (exponentWeight C.w) ∩ Set.Iio 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun b hb => ?_⟩
      have hmem : exponentWeight C.w b ∈ Set.range (exponentWeight C.w) ∩ Set.Iio 1 :=
        ⟨⟨b, rfl⟩, hb⟩
      rw [he] at hmem
      exact absurd hmem (Set.notMem_empty _)
    · obtain ⟨x, hx, hmax⟩ := Set.exists_max_image _ id hfin hne
      have hx1 : x < 1 := Set.mem_Iio.1 hx.2
      refine ⟨1 - x, by linarith, fun b hb => ?_⟩
      have := hmax _ ⟨⟨b, rfl⟩, hb⟩
      simp only [id] at this
      linarith
  have hev1 : ∀ᶠ j in Filter.atTop, 1 - γ / 2 < lb j :=
    hlb.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ j in Filter.atTop, d j * M < γ / 2 := by
    have : Filter.Tendsto (fun j => d j * M) Filter.atTop (nhds 0) := by
      simpa using hd0.mul_const (M : ℝ)
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  refine ⟨j, ?_⟩
  have hφj : ∀ s, φ ((Cd j).Y s) = X s := fun s => by rw [hY j]; exact hφ s
  have hval := (Cd j).value_eq_iInf hφj (g j)
  have hsupp : ∀ b, coeff b (φ (g j)) ≠ 0 → lb j ≤ exponentWeight (Cd j).w b := by
    intro b hb
    have h1 : ENNReal.ofReal (lb j) ≤ ENNReal.ofReal (exponentWeight (Cd j).w b) := by
      refine (hg j).trans ?_
      rw [hval]
      exact iInf₂_le b hb
    have hw0 : 0 ≤ exponentWeight (Cd j).w b :=
      Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) ((Cd j).nonneg s)
    exact (ENNReal.ofReal_le_ofReal_iff hw0).1 h1
  have hwle : ∀ b : σ →₀ ℕ,
      exponentWeight (Cd j).w b ≤ exponentWeight C.w b + d j * (b.degree : ℝ) := by
    intro b
    unfold exponentWeight
    rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hw j s]
    have hb0 : (0 : ℝ) ≤ b s := Nat.cast_nonneg _
    have hdj := hd j
    split_ifs with h
    · rw [h]
      nlinarith
    · nlinarith
  set h := φ (g j) with hhdef
  set h1 : MvPowerSeries σ K := fun b => if 1 ≤ exponentWeight C.w b then coeff b h else 0
    with hh1
  have hsplit : φ.symm h1 + φ.symm (h - h1) = g j := by
    rw [← map_add, add_sub_cancel, hhdef, AlgEquiv.symm_apply_apply]
  rw [← hsplit]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [C.mem_ideal_iff hφ]
    intro b hb
    rw [AlgEquiv.apply_symm_apply] at hb
    by_contra hlt
    apply hb
    show (if 1 ≤ exponentWeight C.w b then coeff b h else 0) = 0
    rw [if_neg hlt]
  · have hord : (M : ℕ∞) ≤ (h - h1).order := by
      apply MvPowerSeries.le_order
      intro b hbM
      rw [map_sub]
      show coeff b h - (if 1 ≤ exponentWeight C.w b then coeff b h else 0) = 0
      by_cases hw1 : 1 ≤ exponentWeight C.w b
      · rw [if_pos hw1, sub_self]
      · rw [if_neg hw1, sub_zero]
        by_contra hne
        have h2 := hsupp b hne
        have h3 := hgap b (not_le.1 hw1)
        have h4 := hwle b
        have h5 : (b.degree : ℝ) < M := by exact_mod_cast hbM
        have h6 : d j * (b.degree : ℝ) ≤ d j * M := by
          have := hd j
          nlinarith
        linarith
    have hm : h - h1 ∈ seriesMaximalIdeal σ K ^ M := (le_seriesOrder_iff_mem_pow _ M).1 hord
    rw [← seriesMaximalIdeal_eq]
    have hmap : Ideal.map φ.symm (seriesMaximalIdeal σ K) ≤ seriesMaximalIdeal σ K := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, mem_seriesMaximalIdeal]
      exact reductionLifts_constantCoeff_equiv φ.symm (mem_seriesMaximalIdeal.1 hx)
    have := Ideal.mem_map_of_mem φ.symm hm
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hmap M this

theorem reductionLifts_chevalley {q n : ℕ} (T : Setting.{u} q n) (I : Ideal T.BB) :
    ∃ M : ℕ, Ideal.comap T.io (I ⊔ IsLocalRing.maximalIdeal T.BB ^ M) ≤
      Ideal.comap T.io I ⊔ IsLocalRing.maximalIdeal T.Lam ^ 2 :=
  ExpansionChevalley.exists_comap_sup_pow_le T I

theorem reductionLifts_weierstrass {k : Type*} [Field k] {n : ℕ}
    (X0 : MvPowerSeries (Fin (n + 1)) (PowerSeries k))
    (h0 : PowerSeries.constantCoeff (constantCoeff X0) = 0)
    (h1 : PowerSeries.constantCoeff (coeff (Finsupp.single 0 1) X0) ≠ 0) :
    ∃ ĉ : MvPowerSeries (Fin n) (PowerSeries k), PowerSeries.constantCoeff (constantCoeff ĉ) = 0 ∧
      ∃ U, IsUnit U ∧ X0 = U * (X 0 - tailEmb (PowerSeries k) n ĉ) :=
  WeierstrassOrderOne.exists_eq_unit_mul X0 h0 h1

theorem reductionLifts_io_tailEmb (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1)
    (g : S.Lam) :
    (plusSetting S ct hint hnu).io (tailEmb (PowerSeries S.k) (m + 1) g) =
      tailEmb S.K' (m + 1) (S.io g) := by
  set P := plusSetting S ct hint hnu with hP
  have hPX := P.io_isExpansion
  have hSX := S.io_isExpansion
  have h := S.expansion_ringHom_eq_of_isIntegral_coeff (τ := Fin (m + 1)) (σ := Fin (m + 2)) S.xi
    S.xi_isIntegral S.xi_nonunit
    (RingHom.comp P.io (tailEmb (PowerSeries S.k) (m + 1)).toRingHom)
    (RingHom.comp (tailEmb S.K' (m + 1)).toRingHom S.io) ?_ ?_ ?_ ?_ ?_
  · exact congrArg (fun F => F g) h
  · intro a
    show P.io (tailEmb (PowerSeries S.k) (m + 1) (C a)) = tailEmb S.K' (m + 1) (S.io (C a))
    have e1 : tailEmb (PowerSeries S.k) (m + 1) (C a) = C a := MvPowerSeries.rename_C _ _
    have e4 : tailEmb S.K' (m + 1) (C (algebraMap (PowerSeries S.k) S.K' a)) =
        C (algebraMap (PowerSeries S.k) S.K' a) := MvPowerSeries.rename_C _ _
    exact ((congrArg P.io e1).trans (hPX.apply_C a)).trans
      (((congrArg (tailEmb S.K' (m + 1)) (hSX.apply_C a)).trans e4).symm)
  · intro i
    show P.io (tailEmb (PowerSeries S.k) (m + 1) (X i)) = tailEmb S.K' (m + 1) (S.io (X i))
    have e1 : tailEmb (PowerSeries S.k) (m + 1) (X i) = X i.succ := MvPowerSeries.rename_X _ _
    have e4 : tailEmb S.K' (m + 1) (C (S.xi i) + X i) = C (S.xi i) + X i.succ := by
      rw [map_add]
      unfold tailEmb
      rw [MvPowerSeries.rename_C, MvPowerSeries.rename_X]
    exact ((congrArg P.io e1).trans (hPX.apply_X i.succ)).trans
      (((congrArg (tailEmb S.K' (m + 1)) (hSX.apply_X i)).trans e4).symm)
  · intro i
    show constantCoeff (P.io (tailEmb (PowerSeries S.k) (m + 1) (X i))) = S.xi i
    have e1 : tailEmb (PowerSeries S.k) (m + 1) (X i) = X i.succ := MvPowerSeries.rename_X _ _
    have e2 : P.io (tailEmb (PowerSeries S.k) (m + 1) (X i)) = C (S.xi i) + X i.succ :=
      (congrArg P.io e1).trans (hPX.apply_X i.succ)
    have e3 : constantCoeff (C (S.xi i) + X i.succ : MvPowerSeries (Fin (m + 2)) S.K') = S.xi i := by
      simp
    exact (congrArg constantCoeff e2).trans e3
  · intro f e
    exact hPX.isIntegral_coeff _ e
  · intro f e
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb]
    rw [MvPowerSeries.coeff_rename]
    exact IsIntegral.sum _ fun x _ => hSX.isIntegral_coeff _ x

theorem reductionLifts_filled_io (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1) (d : ℝ) :
    (plusSetting (S.filled d) ct hint hnu).io = (plusSetting S ct hint hnu).io := by
  have h := (plusSetting S ct hint hnu).io_isExpansion
  exact (plusSetting (S.filled d) ct hint hnu).isExpansion_eq
    (plusSetting (S.filled d) ct hint hnu).io_isExpansion ⟨h.apply_C, h.apply_X, h.isIntegral_coeff⟩

theorem reductionLifts_filled_w (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1) {d : ℝ}
    (hd : 0 < d) (s : Fin (m + 2)) :
    (plusSetting (S.filled d) ct hint hnu).centre.w s =
      if (plusSetting S ct hint hnu).centre.w s = 0 then d
      else (plusSetting S ct hint hnu).centre.w s := by
  refine Fin.cases ?_ (fun t => ?_) s
  · simp [plusSetting]
  · simp only [plusSetting, Fin.cons_succ]
    show S.filledWeights d t = _
    unfold Setting.filledWeights
    split_ifs <;> simp [max_eq_left hd.le]

theorem reductionLifts_filled_pos (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1) {d : ℝ}
    (hd : 0 < d) (s : Fin (m + 2)) : 0 < (plusSetting (S.filled d) ct hint hnu).centre.w s := by
  rw [reductionLifts_filled_w S ct hint hnu hd s]
  split_ifs with h
  · exact hd
  · exact lt_of_le_of_ne ((plusSetting S ct hint hnu).centre.nonneg s) (Ne.symm h)

theorem reductionLifts_mem_maximalIdeal_iff {k : Type*} [Field k] {σ : Type*}
    (g : MvPowerSeries σ (PowerSeries k)) :
    g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ (PowerSeries k)) ↔
      PowerSeries.constantCoeff (constantCoeff g) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem reductionLifts_coeff_mem_sq {k : Type*} [Field k] {n : ℕ}
    {e : MvPowerSeries (Fin (n + 1)) (PowerSeries k)}
    (he : e ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin (n + 1)) (PowerSeries k)) ^ 2) :
    PowerSeries.constantCoeff (coeff (Finsupp.single 0 1) e) = 0 := by
  set red : MvPowerSeries (Fin (n + 1)) (PowerSeries k) →+* MvPowerSeries (Fin (n + 1)) k :=
    MvPowerSeries.map (PowerSeries.constantCoeff (R := k)) with hred
  have hmax : (IsLocalRing.maximalIdeal (MvPowerSeries (Fin (n + 1)) (PowerSeries k))).map red ≤
      seriesMaximalIdeal (Fin (n + 1)) k := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal, hred, MvPowerSeries.constantCoeff_map]
    exact (reductionLifts_mem_maximalIdeal_iff g).1 hg
  have h2 : red e ∈ seriesMaximalIdeal (Fin (n + 1)) k ^ 2 := by
    have := Ideal.mem_map_of_mem red he
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hmax 2 this
  have hord := (le_seriesOrder_iff_mem_pow (red e) 2).2 h2
  have hc : coeff (Finsupp.single 0 1) (red e) = 0 := by
    apply MvPowerSeries.coeff_of_lt_order
    refine lt_of_lt_of_le ?_ hord
    simp
  rw [hred, MvPowerSeries.coeff_map] at hc
  exact hc

theorem reductionLifts_coeff_X_sub {k : Type*} [Field k] {n : ℕ} (a : MvPowerSeries (Fin n) k) :
    coeff (Finsupp.single 0 1) (X 0 - tailEmb k n a : MvPowerSeries (Fin (n + 1)) k) = 1 := by
  rw [map_sub, MvPowerSeries.coeff_X, if_pos rfl]
  have : coeff (Finsupp.single (0 : Fin (n + 1)) 1) (tailEmb k n a) = 0 := by
    unfold tailEmb
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    have h := congrArg (fun y : Fin (n + 1) →₀ ℕ => y 0) hx
    simp only [Finsupp.single_eq_same] at h
    rw [Finsupp.mapDomain_of_notMem_range] at h
    · exact zero_ne_one h
    · rintro ⟨j, hj⟩
      exact Fin.succ_ne_zero j hj
  rw [this, sub_zero]

theorem reductionLifts_sub_facts {k : Type*} [Field k] {n : ℕ}
    (Xj e : MvPowerSeries (Fin (n + 1)) (PowerSeries k)) (a : MvPowerSeries (Fin n) k)
    (ha : constantCoeff a = 0)
    (hr : MvPowerSeries.map (PowerSeries.constantCoeff (R := k)) Xj = X 0 - tailEmb k n a)
    (he : e ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin (n + 1)) (PowerSeries k)) ^ 2) :
    PowerSeries.constantCoeff (constantCoeff (Xj - e)) = 0 ∧
      PowerSeries.constantCoeff (coeff (Finsupp.single 0 1) (Xj - e)) ≠ 0 := by
  have hc0 : PowerSeries.constantCoeff (constantCoeff Xj) = 0 := by
    rw [← MvPowerSeries.constantCoeff_map, hr, map_sub, MvPowerSeries.constantCoeff_X]
    unfold tailEmb
    rw [MvPowerSeries.constantCoeff_rename, ha, sub_zero]
  have hc1 : PowerSeries.constantCoeff (coeff (Finsupp.single 0 1) Xj) = 1 := by
    rw [← MvPowerSeries.coeff_map, hr]
    exact reductionLifts_coeff_X_sub a
  have he0 : PowerSeries.constantCoeff (constantCoeff e) = 0 :=
    (reductionLifts_mem_maximalIdeal_iff e).1 (Ideal.pow_le_self two_ne_zero he)
  have he1 := reductionLifts_coeff_mem_sq he
  refine ⟨?_, ?_⟩
  · rw [map_sub, map_sub, hc0, he0, sub_zero]
  · rw [map_sub, map_sub, hc1, he1, sub_zero]
    exact one_ne_zero

theorem reductionLifts_translate (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (φ : MvPowerSeries (Fin (m + 2)) (PowerSeries S.k) →+* MvPowerSeries (Fin (m + 2)) S.K')
    (hφX : φ (X 0) = C (constantCoeff ct) + X 0)
    (hφt : ∀ g : S.Lam, φ (tailEmb (PowerSeries S.k) (m + 1) g) = tailEmb S.K' (m + 1) (S.io g))
    (C' : Centre (Fin (m + 2)) S.K')
    (hY : C'.Y = Fin.cons (X 0 - tailEmb S.K' (m + 1) (ct - C (constantCoeff ct)))
      (fun s => tailEmb S.K' (m + 1) (S.centre.Y s)))
    (hw0 : C'.w 0 = 1) (hw : ∀ i, C'.w i.succ = S.centre.w i)
    (ĉ : MvPowerSeries (Fin (m + 1)) (PowerSeries S.k))
    (U : MvPowerSeries (Fin (m + 2)) (PowerSeries S.k)) (hU : IsUnit U)
    (X0 : MvPowerSeries (Fin (m + 2)) (PowerSeries S.k)) (hX0 : φ X0 ∈ C'.ideal 1)
    (hXU : X0 = U * (X 0 - tailEmb (PowerSeries S.k) (m + 1) ĉ)) :
    S.io ĉ - ct ∈ S.centre.ideal 1 := by
  have hin : φ (X 0 - tailEmb (PowerSeries S.k) (m + 1) ĉ) ∈ C'.ideal 1 := by
    obtain ⟨v, hv⟩ := (hU.map φ).exists_left_inv
    have : φ (X 0 - tailEmb (PowerSeries S.k) (m + 1) ĉ) = v * φ X0 := by
      rw [hXU, map_mul, ← mul_assoc, hv, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ hX0
  rw [map_sub, hφX, hφt] at hin
  have hY0 : C'.Y 0 ∈ C'.ideal 1 := by
    have := C'.Y_mem_ideal 0
    rwa [hw0] at this
  have key : tailEmb S.K' (m + 1) (ct - S.io ĉ) ∈ C'.ideal 1 := by
    have : tailEmb S.K' (m + 1) (ct - S.io ĉ) =
        (C (constantCoeff ct) + X 0 - tailEmb S.K' (m + 1) (S.io ĉ)) - C'.Y 0 := by
      rw [hY, Fin.cons_zero]
      simp only [map_sub]
      unfold tailEmb
      rw [MvPowerSeries.rename_C]
      ring
    rw [this]
    exact sub_mem hin hY0
  have h1 := mem_ideal_of_tailEmb_mem S.centre C' (c := ct - C (constantCoeff ct))
    (by simp) hY hw 1 key
  rw [← neg_sub]
  exact neg_mem h1

theorem reductionLifts_exists_translation (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1) (d : ℕ → ℝ)
    (hd : ∀ j, 0 < d j ∧ d j ≤ 1) (hd0 : Filter.Tendsto d Filter.atTop (nhds 0))
    (a : ℕ → S.Ser) (ha0 : ∀ j, MvPowerSeries.constantCoeff (a j) = 0) (lb : ℕ → ℝ)
    (hlb : Filter.Tendsto lb Filter.atTop (nhds 1))
    (hlift : ∀ j, ENNReal.ofReal (lb j) ≤
      (plusSetting (S.filled (d j)) ct hint hnu).ubar
          (MvPowerSeries.X 0 - tailEmb S.k (m + 1) (a j))) :
    ∃ ĉ : S.Lam, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff ĉ) = 0 ∧
      S.io ĉ - ct ∈ S.centre.ideal 1 := by
  set P := plusSetting S ct hint hnu with hP
  have hlift' : ∀ j, ∃ Xj : P.Lam,
      MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) Xj =
        MvPowerSeries.X 0 - tailEmb S.k (m + 1) (a j) ∧
      ENNReal.ofReal (lb j) ≤ (plusSetting (S.filled (d j)) ct hint hnu).centre.value (P.io Xj) := by
    intro j
    set Q := plusSetting (S.filled (d j)) ct hint hnu with hQ
    have hwQ : ∀ s, 0 < Q.centre.w s := reductionLifts_filled_pos S ct hint hnu (hd j).1
    have hne : (MvPowerSeries.X 0 - tailEmb S.k (m + 1) (a j) : MvPowerSeries (Fin (m + 2)) S.k) ≠ 0 := by
      intro h
      have := reductionLifts_coeff_X_sub (a j)
      rw [h, map_zero] at this
      exact zero_ne_one this
    obtain ⟨Xj, hXr, hXn⟩ := Q.exists_lift_nuK_eq_ubar hwQ hne
    refine ⟨Xj, hXr, ?_⟩
    rw [← reductionLifts_filled_io S ct hint hnu (d j)]
    show _ ≤ Q.nuK Xj
    rw [hXn]
    exact hlift j
  choose Xs hXr hXv using hlift'
  obtain ⟨M, hM⟩ := reductionLifts_chevalley P (P.centre.ideal 1)
  obtain ⟨j, hj⟩ := reductionLifts_centre_approx P.centre d (fun j => (hd j).1) hd0
    (fun j => (plusSetting (S.filled (d j)) ct hint hnu).centre) (fun j => rfl)
    (fun j s => reductionLifts_filled_w S ct hint hnu (hd j).1 s) (fun j => P.io (Xs j)) lb hlb hXv M
  have hmem : Xs j ∈ Ideal.comap P.io (P.centre.ideal 1) ⊔ IsLocalRing.maximalIdeal P.Lam ^ 2 :=
    hM (Ideal.mem_comap.2 hj)
  obtain ⟨X0, hX0, e, he, hsum⟩ := Submodule.mem_sup.1 hmem
  have hXj := reductionLifts_sub_facts (k := S.k) (n := m + 1) (Xs j) e (a j) (ha0 j) (hXr j) he
  obtain ⟨ĉ, hĉ0, U, hU, hXU⟩ := reductionLifts_weierstrass (k := S.k) (n := m + 1) (Xs j - e)
    hXj.1 hXj.2
  refine ⟨ĉ, hĉ0, ?_⟩
  have hX0e : X0 = Xs j - e := by rw [← hsum, add_sub_cancel_right]
  have hX0' : P.io X0 ∈ P.centre.ideal 1 := Ideal.mem_comap.1 hX0
  rw [hX0e] at hX0'
  exact reductionLifts_translate S ct P.io (P.io_isExpansion.apply_X 0)
    (reductionLifts_io_tailEmb S ct hint hnu) P.centre rfl rfl (fun _ => rfl) ĉ U hU (Xs j - e)
    hX0' hXU

end MonicSystem

end LargeCharacteristic

end
