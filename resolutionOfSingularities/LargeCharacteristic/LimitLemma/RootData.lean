import LargeCharacteristic.LimitLemma.ProjectedData
import LargeCharacteristic.LimitLemma.ClusterLemma
import LargeCharacteristic.LimitLemma.CentreValuation
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.LimitLemma.RootLiftSteps
import LargeCharacteristic.LimitLemma.RootSplit
import LargeCharacteristic.LimitLemma.TailSetting

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

variable {p n : ℕ}

def rootPolySeries (S : Setting.{u} p (n + 2)) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (W : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) : S.Ser :=
  W.eval₂ S.embA.toRingHom (X 0 - S.embA c)

def rootOrdCentre (k : Type*) [Field k] (m : ℕ) : Centre (Fin m) k :=
  Centre.standard (fun _ => (1 : ℝ)) fun _ => zero_le_one

def rootLift {k : Type*} [Field k] {m : ℕ} (c : MvPowerSeries (Fin m) k) :
    MvPowerSeries (Fin m) (PowerSeries k) :=
  MvPowerSeries.map (algebraMap k (PowerSeries k)) c

private theorem rootData_toWithTop_nonneg (x : ℝ≥0∞) : 0 ≤ centreValuation_toWithTop x := by
  rw [← centreValuation_toWithTop_zero]
  exact centreValuation_toWithTop_monotone (zero_le : (0 : ℝ≥0∞) ≤ x)

private theorem rootData_toWithTop_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    centreValuation_toWithTop x ≠ ⊤ := by
  lift x to ℝ≥0 using hx
  rw [centreValuation_toWithTop_coe]
  exact WithTop.coe_ne_top

private theorem rootData_centreValuation_nonneg {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) (a : MvPowerSeries σ k) : 0 ≤ centreValuation C a :=
  rootData_toWithTop_nonneg _

private theorem rootData_centreValuation_ne_top {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {a : MvPowerSeries σ k} (ha : a ≠ 0) : centreValuation C a ≠ ⊤ :=
  rootData_toWithTop_ne_top (C.value_ne_top ha)

private theorem rootData_le_weight {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k} (hφ : ∀ s, φ (C.Y s) = X s)
    {a : MvPowerSeries σ k} {s : ℝ} (hs : (s : WithTop ℝ) ≤ centreValuation C a)
    {e : σ →₀ ℕ} (he : coeff e (φ a) ≠ 0) : s ≤ exponentWeight C.w e := by
  have hw : 0 ≤ exponentWeight C.w e :=
    Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg t)
  have h1 : C.value a ≤ ENNReal.ofReal (exponentWeight C.w e) := by
    rw [C.value_eq_iInf hφ]
    exact iInf₂_le e he
  have h2 := centreValuation_toWithTop_monotone h1
  rw [centreValuation_apply] at hs
  have h3 := hs.trans h2
  rw [ENNReal.ofReal_eq_coe_nnreal hw, centreValuation_toWithTop_coe] at h3
  exact_mod_cast h3

private theorem rootData_le_of_weight {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k} (hφ : ∀ s, φ (C.Y s) = X s)
    {a : MvPowerSeries σ k} {u : ℝ} (hu : ∀ e, coeff e (φ a) ≠ 0 → u ≤ exponentWeight C.w e) :
    (u : WithTop ℝ) ≤ centreValuation C a := by
  rcases le_or_gt u 0 with h0 | h0
  · exact (WithTop.coe_le_coe.2 h0).trans (rootData_centreValuation_nonneg C a)
  · have hmem : a ∈ C.ideal u := (C.mem_ideal_iff hφ u a).2 hu
    have hv := C.le_value (a := ⟨u, h0.le⟩) hmem
    rw [centreValuation_apply]
    exact centreValuation_toWithTop_monotone hv

namespace ProjectedData

variable {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} (P : ProjectedData g S)

def rootLift (c : MvPowerSeries (Fin (n + 1)) S.k) :
    MvPowerSeries (Fin (n + 1)) (PowerSeries S.k) :=
  MvPowerSeries.map (algebraMap S.k (PowerSeries S.k)) c

private theorem rootData_ord_eq (a : MvPowerSeries (Fin (n + 1)) S.k) :
    centreValuation (rootOrdCentre S.k (n + 1)) a =
      centreValuation (⟨P.Xp, fun _ => 1, P.Xp_isParameters, fun _ => zero_le_one⟩ :
        Centre (Fin (n + 1)) S.k) a := by
  have hE : (⟨P.Xp, fun _ => (1 : ℝ), P.Xp_isParameters, fun _ => zero_le_one⟩ :
      Centre (Fin (n + 1)) S.k).Equiv (rootOrdCentre S.k (n + 1)) := by
    refine Centre.equiv_of_mem_ideal (rootOrdCentre S.k (n + 1)) P.Xp_isParameters fun s => ?_
    refine ((rootOrdCentre S.k (n + 1)).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) _ _).2
      fun e he => ?_
    have hc : constantCoeff (P.Xp s) = 0 :=
      mem_seriesMaximalIdeal.1 (P.Xp_isParameters.mem_maximalIdeal s)
    have he0 : e ≠ 0 := by
      rintro rfl
      exact he (by simpa using hc)
    obtain ⟨t, ht⟩ : ∃ t, e t ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact he0 (Finsupp.ext hcon)
    show (1 : ℝ) ≤ ∑ i, (e i : ℝ) * 1
    have h1 : (1 : ℝ) ≤ e t := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ht
    refine h1.trans ?_
    simpa using Finset.single_le_sum (f := fun i => (e i : ℝ))
      (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ t)
  rw [centreValuation_apply, centreValuation_apply, hE.value_eq]

theorem rootSetting_exists (Z : ℝ≥0) (c0 : MvPowerSeries (Fin (n + 1)) S.k) :
    ∃ RS : RootSetting (MvPowerSeries (Fin (n + 1)) S.k)
        (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)) (MvPowerSeries (Fin (n + 1)) S.K'),
      RS.red = P.tail.red ∧ RS.incl = P.tail.io ∧ RS.R = S.maxWeight ∧ RS.Z = Z ∧
      RS.nuLow = centreValuation P.tail.centre ∧ RS.vb = centreValuation (P.vZ 0) ∧
      RS.ord = centreValuation (rootOrdCentre S.k (n + 1)) ∧
      RS.nu = centreValuation (P.vZ Z) ∧
      RS.centre = P.ctilde - RS.incl (rootLift c0) := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable P.Xp).1 P.Xp_isParameters
  refine ⟨{
    red := P.tail.red
    red_surjective := UbarHasse.red_surjective P.tail
    incl := P.tail.io
    incl_injective := P.tail.io_injective
    R := S.maxWeight
    R_pos := lt_of_lt_of_le (P.b_pos 0) (P.b_le 0)
    Z := Z
    Z_nonneg := Z.2
    nuLow := centreValuation P.tail.centre
    vb := centreValuation (P.vZ 0)
    ord := centreValuation (rootOrdCentre S.k (n + 1))
    nu := centreValuation (P.vZ Z)
    vb_nonneg := rootData_centreValuation_nonneg _
    ord_nonneg := rootData_centreValuation_nonneg _
    nu_nonneg := rootData_centreValuation_nonneg _
    vb_ne_top := fun _ ha => rootData_centreValuation_ne_top _ ha
    ord_ne_top := fun _ ha => rootData_centreValuation_ne_top _ ha
    nu_ne_top := fun _ ha => rootData_centreValuation_ne_top _ ha
    nuLow_ne_top := fun _ ha => rootData_centreValuation_ne_top _ ha
    centre := P.ctilde - P.tail.io (rootLift c0)
    nuLow_le_vb := fun e => by
      rw [centreValuation_apply, centreValuation_apply]
      refine centreValuation_toWithTop_monotone ?_
      refine iSup₂_le fun a ha => (P.vZ 0).le_value ?_
      have h1 : P.tail.red e ∈ P.tail.Fbar a := Ideal.mem_map_of_mem _ ha
      have h2 := P.dominates_tail a a.2 h1
      refine Centre.ideal_mono_of_le ⟨P.Xp, P.b, P.Xp_isParameters, fun i => (P.b_pos i).le⟩
        (P.vZ 0) rfl (fun s => ?_) a h2
      show P.b s ≤ P.b s + ((0 : ℝ≥0) : ℝ)
      simp
    add_le_nu := fun a s t hs ht => by
      have hs' : ∀ e, coeff e (φ a) ≠ 0 → s ≤ exponentWeight (P.vZ 0).w e :=
        fun e he => rootData_le_weight (P.vZ 0) (φ := φ) hφ hs he
      rw [P.rootData_ord_eq a] at ht
      have ht' : ∀ e, coeff e (φ a) ≠ 0 → t ≤ exponentWeight (fun _ => (1 : ℝ)) e :=
        fun e he => rootData_le_weight (⟨P.Xp, fun _ => 1, P.Xp_isParameters,
          fun _ => zero_le_one⟩ : Centre (Fin (n + 1)) S.k) (φ := φ) hφ ht he
      refine rootData_le_of_weight (P.vZ Z) (φ := φ) hφ fun e he => ?_
      have h1 := hs' e he
      have h2 := ht' e he
      have hsplit : exponentWeight (P.vZ Z).w e =
          exponentWeight (P.vZ 0).w e + (Z : ℝ) * exponentWeight (fun _ => (1 : ℝ)) e := by
        simp only [vZ, exponentWeight, NNReal.coe_zero, add_zero, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, mul_one]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hsplit]
      have hZ : (0 : ℝ) ≤ Z := Z.2
      nlinarith }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def rootSetting (Z : ℝ≥0) (c0 : MvPowerSeries (Fin (n + 1)) S.k) :
    RootSetting (MvPowerSeries (Fin (n + 1)) S.k)
      (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)) (MvPowerSeries (Fin (n + 1)) S.K') :=
  Classical.choose (P.rootSetting_exists Z c0)

theorem rootSetting_spec (Z : ℝ≥0) (c0 : MvPowerSeries (Fin (n + 1)) S.k) :
    (P.rootSetting Z c0).red = P.tail.red ∧ (P.rootSetting Z c0).incl = P.tail.io ∧
      (P.rootSetting Z c0).R = S.maxWeight ∧ (P.rootSetting Z c0).Z = Z ∧
      (P.rootSetting Z c0).nuLow = centreValuation P.tail.centre ∧
      (P.rootSetting Z c0).vb = centreValuation (P.vZ 0) ∧
      (P.rootSetting Z c0).ord = centreValuation (rootOrdCentre S.k (n + 1)) ∧
      (P.rootSetting Z c0).nu = centreValuation (P.vZ Z) ∧
      (P.rootSetting Z c0).centre = P.ctilde - (P.rootSetting Z c0).incl (rootLift c0) :=
  Classical.choose_spec (P.rootSetting_exists Z c0)

private theorem rootData_withTop_ext {x y : WithTop ℝ}
    (h : ∀ t : ℝ, (t : WithTop ℝ) ≤ x ↔ (t : WithTop ℝ) ≤ y) : x = y := by
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => rfl
    | coe b =>
      have := (h (b + 1)).1 le_top
      exact absurd (WithTop.coe_le_coe.1 this) (by linarith)
  | coe a =>
    induction y using WithTop.recTopCoe with
    | top =>
      have := (h (a + 1)).2 le_top
      exact absurd (WithTop.coe_le_coe.1 this) (by linarith)
    | coe b =>
      have h1 := WithTop.coe_le_coe.1 ((h a).1 le_rfl)
      have h2 := WithTop.coe_le_coe.1 ((h b).2 le_rfl)
      rw [le_antisymm h2 h1]

theorem rootData_finSuccEquiv_eval₂ {K : Type*} [Field K] {m : ℕ}
    (q : Polynomial (MvPowerSeries (Fin m) K)) (e : MvPowerSeries (Fin m) K) :
    MvPowerSeries.finSuccEquiv K m (q.eval₂ (tailEmb K m).toRingHom (X 0 + tailEmb K m e)) =
      ((q.comp (Polynomial.X + Polynomial.C e) : Polynomial _) : PowerSeries _) := by
  set F := MvPowerSeries.finSuccEquiv K m with hF
  have h1 := Polynomial.hom_eval₂ q (tailEmb K m).toRingHom (F : MvPowerSeries (Fin (m + 1)) K →+*
    PowerSeries (MvPowerSeries (Fin m) K)) (X 0 + tailEmb K m e)
  have hf : (F : MvPowerSeries (Fin (m + 1)) K →+* PowerSeries (MvPowerSeries (Fin m) K)).comp
      (tailEmb K m).toRingHom = (Polynomial.coeToPowerSeries.ringHom).comp Polynomial.C :=
    RingHom.ext fun u => by
      simp [hF, rootSplit_finSuccEquiv_tailEmb, Polynomial.coe_C]
  have hx : F (X 0 + tailEmb K m e) =
      Polynomial.coeToPowerSeries.ringHom (Polynomial.X + Polynomial.C e) := by
    simp [hF, rootSplit_finSuccEquiv_tailEmb, Polynomial.coe_C, Polynomial.coe_X]
  rw [RingHom.coe_coe] at h1
  rw [h1, hf, hx, ← Polynomial.hom_eval₂, Polynomial.coeToPowerSeries.ringHom_apply]
  rfl

theorem rootSetting_exists_lift (Z : ℝ≥0) (c0 : MvPowerSeries (Fin (n + 1)) S.k)
    (hc0 : constantCoeff c0 = 0) (W : Polynomial (MvPowerSeries (Fin (n + 1)) S.k))
    (hW : IsWeierstrassPoly W) (hw : ∀ i, 0 < S.centre.w i) :
    ∃ Wt : Polynomial (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)),
      Wt.Monic ∧ Wt.natDegree = W.natDegree ∧ (P.rootSetting Z c0).redPoly Wt = W ∧
      (P.rootSetting Z c0).nuKO Wt = centreValuation_toWithTop (S.ubar (rootPolySeries S c0 W)) := by
  classical
  obtain ⟨hred, hincl, hRR, -, hnuLow, -, -, -, hcentre⟩ := P.rootSetting_spec Z c0
  set h := rootPolySeries S c0 W with hhdef
  have hh : h ≠ 0 := by
    intro h0
    have h1 : MvPowerSeries.finSuccEquiv S.k (n + 1) h =
        ((W.comp (Polynomial.X + Polynomial.C (-c0)) : Polynomial _) : PowerSeries _) := by
      rw [← rootData_finSuccEquiv_eval₂]
      congr 1
      rw [hhdef, rootPolySeries, map_neg, ← sub_eq_add_neg]
    rw [h0, map_zero] at h1
    have hmon : (W.comp (Polynomial.X + Polynomial.C (-c0))).Monic :=
      hW.1.comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
    exact hmon.ne_zero (Polynomial.coe_eq_zero_iff.1 h1.symm)
  obtain ⟨ht, htred, htnu⟩ := S.exists_lift_nuK_eq_ubar hw hh
  obtain ⟨U, Wt, hU, hmon, hdeg, hmapred, heq⟩ :=
    rootLift_exists_weierstrass S c0 hc0 W hW ht htred
  refine ⟨Wt, hmon, hdeg, ?_, ?_⟩
  · rw [RootSetting.redPoly, hred]
    exact hmapred

  set H := Wt.eval₂ (tailEmb (PowerSeries S.k) (n + 1)).toRingHom
    (X 0 - tailEmb (PowerSeries S.k) (n + 1)
      (MvPowerSeries.map (algebraMap S.k (PowerSeries S.k)) c0)) with hH
  have hvalH : S.centre.value (S.io H) = S.ubar h := by
    rw [← htnu, Setting.nuK, heq, map_mul, S.centre.value_mul]
    have hU0 := S.nuK_eq_zero_of_isUnit hU
    rw [Setting.nuK] at hU0
    rw [hU0, zero_add]

  set d : MvPowerSeries (Fin (n + 1)) S.K' := P.ctilde - C (S.xi 0) with hd
  have hd0 : constantCoeff d = 0 := by
    rw [hd, map_sub, P.constantCoeff_ctilde, constantCoeff_C, sub_self]
  set ch : MvPowerSeries (Fin (n + 1)) S.K' :=
    P.ctilde - P.tail.io (MvPowerSeries.map (algebraMap S.k (PowerSeries S.k)) c0) with hch
  set gp := Wt.map P.tail.io with hgp
  have hio := S.io_isExpansion
  have hioH : S.io H = gp.eval₂ (tailEmb S.K' (n + 1)).toRingHom
      ((X 0 - tailEmb S.K' (n + 1) d) + tailEmb S.K' (n + 1) ch) := by
    rw [hH, Polynomial.hom_eval₂, hgp, Polynomial.eval₂_map]
    congr 1
    · exact RingHom.ext fun v => S.io_tailEmb P.a P.a_isParameters v
    · rw [map_sub, hio.apply_X 0, S.io_tailEmb P.a P.a_isParameters, hd, hch, map_sub, map_sub]
      have hCxi : tailEmb S.K' (n + 1) (C (S.xi 0)) = C (S.xi 0) := rename_C _ _
      rw [hCxi]
      ring
  have hshift : rootShift d (S.io H) = gp.eval₂ (tailEmb S.K' (n + 1)).toRingHom
      (X 0 + tailEmb S.K' (n + 1) ch) := by
    have h1 := Polynomial.hom_eval₂ gp (tailEmb S.K' (n + 1)).toRingHom
      ((rootShift d : MvPowerSeries (Fin (n + 2)) S.K' ≃ₐ[S.K'] MvPowerSeries (Fin (n + 2)) S.K') :
        MvPowerSeries (Fin (n + 2)) S.K' →+* MvPowerSeries (Fin (n + 2)) S.K')
      ((X 0 - tailEmb S.K' (n + 1) d) + tailEmb S.K' (n + 1) ch)
    rw [RingHom.coe_coe] at h1
    rw [hioH, h1]
    congr 1
    · exact RingHom.ext fun v => rootShift_tailEmb d v
    · rw [map_add, rootShift_X_sub hd0, rootShift_tailEmb]
  have hcoef : ∀ l, rootCoeff d (S.io H) l = (gp.comp (Polynomial.X + Polynomial.C ch)).coeff l := by
    intro l
    rw [rootCoeff, hshift, rootData_finSuccEquiv_eval₂, Polynomial.coeff_coe]
  obtain ⟨C', hC'Y, hC'w, hE⟩ := P.centre_equiv
  have hYsplit : C'.Y = Fin.cons (X 0 - tailEmb S.K' (n + 1) d)
      fun i => tailEmb S.K' (n + 1) (P.tail.centre.Y i) := by
    rw [hC'Y, hd, map_sub]
    have hCxi : tailEmb S.K' (n + 1) (C (S.xi 0)) = C (S.xi 0) := rename_C _ _
    rw [hCxi]
    congr 1
    ring
  have hwsplit : C'.w = Fin.cons S.maxWeight P.tail.centre.w := by
    rw [hC'w]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]; exact P.w_zero
    · rw [Fin.cons_succ]
  have hsplit := rootSplit_le_centreValuation_iff P.tail.centre C' hd0 S.maxWeight hYsplit hwsplit
    (S.io H)

  rw [RootSetting.nuKO, RootSetting.nuK, hincl, hnuLow, hcentre, hRR, hincl]
  rw [← hvalH, hE.value_eq, ← centreValuation_apply]
  refine rootData_withTop_ext fun t => ?_
  rw [le_rootGaussValue_iff, hsplit]
  refine forall_congr' fun l => ?_
  rw [hcoef]
  rfl

end ProjectedData

theorem rootPolySeries_ubar_unit_mul (S : Setting.{u} p (n + 2)) (U h : S.Ser) (hU : IsUnit U) :
    S.ubar (U * h) = S.ubar h := by
  have key : ∀ a : ℝ, U * h ∈ S.Fbar a ↔ h ∈ S.Fbar a := fun a =>
    ⟨fun H => by
      obtain ⟨u, rfl⟩ := hU
      have := Ideal.mul_mem_left (S.Fbar a) (↑u⁻¹ : S.Ser) H
      rwa [← mul_assoc, Units.inv_mul, one_mul] at this,
     fun H => Ideal.mul_mem_left _ U H⟩
  unfold Setting.ubar
  simp_rw [key]

private theorem rootData_value_pos {k : Type*} [Field k] {m : ℕ} (C : Centre (Fin m) k)
    (hC : ∀ i, 0 < C.w i) (a : MvPowerSeries (Fin m) k)
    (ha : a ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) k)) :
    0 < centreValuation C a := by
  obtain ⟨ε, hε, hεw⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ C.w i := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i0, hi0⟩ := Finite.exists_min C.w
      exact ⟨C.w i0, hC i0, hi0⟩
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  have hφa : constantCoeff (φ a) = 0 := by
    have h1 : φ a ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) k) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      intro hu
      exact ha (by simpa using hu.map φ.symm)
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal] at h1
    exact h1
  have hmem : a ∈ C.ideal ε := by
    refine (C.mem_ideal_iff hφ ε a).2 fun b hb => ?_
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hb (by simpa using hφa)
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hb0 (Finsupp.ext hcon)
    have hterm : ε ≤ (b s : ℝ) * C.w s := by
      have h1 : (1 : ℝ) ≤ b s := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hs
      nlinarith [hεw s, hC s]
    refine hterm.trans ?_
    unfold exponentWeight
    exact Finset.single_le_sum (f := fun t => (b t : ℝ) * C.w t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg t)) (Finset.mem_univ s)
  have hv := C.le_value (a := ⟨ε, hε.le⟩) hmem
  rw [centreValuation_apply]
  have : ((ε : ℝ) : WithTop ℝ) ≤ centreValuation_toWithTop (C.value a) := by
    have := centreValuation_toWithTop_monotone hv
    exact this
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 hε) this

theorem rootPolySeries_nuHat_root_pos {k : Type*} [Field k] {m : ℕ} (C : Centre (Fin m) k)
    (hC : ∀ i, 0 < C.w i) {F : Type*} [Field F] [Algebra (MvPowerSeries (Fin m) k) F]
    (nuHat : RealValuation F)
    (hnuHat : ∀ a, nuHat (algebraMap (MvPowerSeries (Fin m) k) F a) = centreValuation C a)
    (W : Polynomial (MvPowerSeries (Fin m) k)) (hW : IsWeierstrassPoly W) (θ : F)
    (hθ : Polynomial.aeval θ W = 0) : 0 < nuHat θ := by
  classical
  obtain ⟨hmon, hcoef⟩ := hW
  by_contra hneg
  push Not at hneg
  have hne : nuHat θ ≠ ⊤ := fun h => by rw [h] at hneg; exact absurd hneg (by simp)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
  have ht0 : t ≤ 0 := by rw [← ht] at hneg; exact_mod_cast hneg
  set r := W.natDegree with hr
  have hsum : θ ^ r = -∑ i ∈ Finset.range r,
      algebraMap (MvPowerSeries (Fin m) k) F (W.coeff i) * θ ^ i := by
    have h1 := hθ
    rw [hmon.as_sum, map_add, map_sum] at h1
    simp only [Polynomial.aeval_X_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow] at h1
    rw [eq_neg_iff_add_eq_zero]
    exact h1
  have hlhs : nuHat (θ ^ r) = ((r * t : ℝ) : WithTop ℝ) := by
    rw [AddValuation.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hlt : ((r * t : ℝ) : WithTop ℝ) < nuHat (∑ i ∈ Finset.range r,
      algebraMap (MvPowerSeries (Fin m) k) F (W.coeff i) * θ ^ i) := by
    refine AddValuation.map_lt_sum _ (WithTop.coe_ne_top) fun i hi => ?_
    have hi' : i < r := Finset.mem_range.1 hi
    rw [AddValuation.map_mul, AddValuation.map_pow, hnuHat, ← ht, ← WithTop.coe_nsmul,
      nsmul_eq_mul]
    have hpos := rootData_value_pos C hC _ (hcoef i hi')
    have hit : (r : ℝ) * t ≤ (i : ℝ) * t :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast hi'.le) ht0
    generalize centreValuation C (W.coeff i) = x at hpos ⊢
    induction x using WithTop.recTopCoe with
    | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
    | coe x =>
      rw [← WithTop.coe_add]
      have : (0 : ℝ) < x := by exact_mod_cast hpos
      exact WithTop.coe_lt_coe.2 (by linarith)
  rw [hsum, AddValuation.map_neg] at hlhs
  rw [hlhs] at hlt
  exact lt_irrefl _ hlt

def rootProfile {F : Type*} [Field F] (nuHat : RealValuation F) {r : ℕ} (th : Fin r → F)
    (t : ℝ) : WithTop ℝ :=
  ∑ a, min (nuHat (th a)) (t : WithTop ℝ)

namespace ProjectedData

variable {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)}

structure HypZ [Fact p.Prime] (P : ProjectedData g S) (sc : P.ScaleData) (pr : P.ScalePair sc)
    (ep0 : ℝ) : Prop where
  conditionG : ConditionG (n + 2) g.c p
  eta_pos : 0 < P.eta
  Z0_gt : gaugeC0 * max sc.Xs (P.deltaLow / p) < P.Z0
  ep0_pos : 0 < ep0
  ep0_le : ep0 ≤ gaugeC0 * max sc.Xs (P.deltaLow / p) / 10
  ep0_le' : ep0 ≤ sc.Xs * (⨅ i, P.b i) / (4 * S.maxWeight)
  Z0_le_Za : (P.Z0 : ℝ) ≤ pr.Za
  Za_lt : (pr.Za : ℝ) < P.Z0 + ep0
  conditionBPrime : pr.ConditionBPrime
  weights_pos : ∀ i, 0 < S.centre.w i

variable [Fact p.Prime] {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc}
  {ep0 : ℝ}

theorem HypZ.numbers (h : HypZ P sc pr ep0) :
    9 / 10 * (gaugeC0 * max sc.Xs (P.deltaLow / p)) ≤ (P.Z0 : ℝ) - ep0 ∧
      900 * sc.Xs ≤ (P.Z0 : ℝ) - ep0 ∧ 900 * (P.deltaLow / p) ≤ (P.Z0 : ℝ) - ep0 ∧
      (P.Z0 : ℝ) - ep0 ≤ sc.Z1 ∧ 0 < sc.Xs ∧ 0 < S.maxWeight - 100 * sc.Xs ∧
      0 ≤ P.deltaLow ∧ 2 * ep0 / (⨅ i, P.b i) ≤ sc.Xs / (2 * S.maxWeight) := by
  have hC0 : gaugeC0 = 1000 := rfl
  have hdelta : gaugeDelta = 1 / 10000 := rfl
  have hR : 0 < S.maxWeight := lt_of_lt_of_le (P.b_pos 0) (P.b_le 0)
  have hD : 0 ≤ P.deltaLow := P.defect_nonneg
  have hZ1 : 0 < sc.Z1 := by
    have h1 := sc.Z1_ge
    have h2 : 0 < max P.eta P.deltaLow := lt_of_lt_of_le h.eta_pos (le_max_left _ _)
    have hL : gaugeL = 100 := rfl
    rw [hL] at h1
    nlinarith
  have hM : 0 < P.constM := by
    have hc1 := g.pos 1
    have hcl := g.pos (Fin.last (n + 1))
    unfold constM gaugeM gaugeBstar gaugeLn gaugeL gaugeC0
    have := gaugeKappa_pos (n + 2 - 1)
    positivity
  have hXs : 0 < sc.Xs := lt_of_lt_of_le (by positivity) sc.Xs_ge
  have hmb : 0 < ⨅ i, P.b i := by
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := P.b)
    rw [← hi]
    exact P.b_pos i
  have hmax1 : sc.Xs ≤ max sc.Xs (P.deltaLow / p) := le_max_left _ _
  have hmax2 : P.deltaLow / p ≤ max sc.Xs (P.deltaLow / p) := le_max_right _ _
  have hZ0 := h.Z0_gt
  have hep := h.ep0_le
  have hep' := h.ep0_le'
  have hZa := pr.Za_le
  have hZ0a := h.Z0_le_Za
  have hep0 := h.ep0_pos
  have hXd := sc.Xs_le_delta
  rw [hC0] at hZ0 hep ⊢
  rw [hdelta] at hXd
  refine ⟨by linarith, by linarith, by linarith, by linarith, hXs, by linarith, hD, ?_⟩
  rw [div_le_div_iff₀ hmb (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hep'
  nlinarith

end ProjectedData

end LimitLemma

end LargeCharacteristic
