import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.LimitLemma.RootSplit
import LargeCharacteristic.LimitLemma.BaseChange
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.LimitLemma.RootTestSteps
import LargeCharacteristic.LimitLemma.GaussValueFacts
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.Invariant.ReductionNorm

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma MvPowerSeries
open scoped ENNReal

universe u

variable {p m : ℕ} {ι : Type*}

theorem reductionPlus_mem_ideal_of_value {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {g : MvPowerSeries σ k} {a : ℝ} (h : ENNReal.ofReal a ≤ C.value g) : g ∈ C.ideal a := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.mem_ideal_iff hφ]
  intro b hb
  have hw : 0 ≤ exponentWeight C.w b :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg s)
  have h1 : C.value g ≤ ENNReal.ofReal (exponentWeight C.w b) := by
    rw [C.value_eq_iInf hφ]
    exact iInf₂_le b hb
  exact (ENNReal.ofReal_le_ofReal_iff hw).1 (h.trans h1)

theorem reductionPlus_mem_ideal_of_le {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {g : MvPowerSeries σ k} {a : ℝ} (h : (a : WithTop ℝ) ≤ centreValuation C g) : g ∈ C.ideal a := by
  apply reductionPlus_mem_ideal_of_value
  rw [centreValuation_apply] at h
  induction hv : C.value g using ENNReal.recTopCoe with
  | top => exact le_top
  | coe y =>
    rw [hv, centreValuation_toWithTop_coe, WithTop.coe_le_coe] at h
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact h

theorem reductionPlus_le_centreValuation {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {g : MvPowerSeries σ k} {a : ℝ} (ha0 : 0 ≤ a) (h : g ∈ C.ideal a) :
    ((a : ℝ) : WithTop ℝ) ≤ centreValuation C g := by
  have h1 := C.le_value (a := ⟨a, ha0⟩) h
  rw [centreValuation_apply]
  have h2 := centreValuation_toWithTop_monotone h1
  convert h2 using 1
  exact (centreValuation_toWithTop_coe ⟨a, ha0⟩).symm

theorem reductionPlus_maxWeight (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1)
    (hw1 : ∀ s, S.centre.w s ≤ 1) : (plusSetting S ct hint hnu).maxWeight = 1 := by
  unfold Setting.maxWeight
  apply le_antisymm
  · refine ciSup_le fun s => ?_
    refine Fin.cases ?_ (fun j => ?_) s
    · simp [plusSetting]
    · simpa [plusSetting] using hw1 j
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [plusSetting])

theorem reductionPlus_dominates_cap (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1)
    (hw1 : ∀ s, S.centre.w s ≤ 1) (V : Centre (Fin (m + 1)) S.k) (a : S.Ser)
    (ha0 : constantCoeff a = 0) (Z : ℝ) (hZ : 0 ≤ Z)
    (h : (plusSetting S ct hint hnu).Dominates
      (reductionPlusCentre V a ha0 (fun s => V.w s + Z) fun s => add_nonneg (V.nonneg s) hZ)) :
    (plusSetting S ct hint hnu).Dominates
      (reductionPlusCentre V a ha0 (fun s => min (V.w s + Z) 1)
        fun s => le_min (add_nonneg (V.nonneg s) hZ) zero_le_one) := by
  refine (plusSetting S ct hint hnu).dominates_min_maxWeight h _ rfl ?_
  rw [reductionPlus_maxWeight S ct hint hnu hw1]
  funext s
  refine Fin.cases ?_ (fun j => ?_) s
  · simp [reductionPlusCentre]
  · simp [reductionPlusCentre]

theorem reductionPlus_red_eval₂ {k : Type*} [Field k] {n : ℕ}
    (f : Polynomial (MvPowerSeries (Fin n) (PowerSeries k))) :
    MvPowerSeries.map (PowerSeries.constantCoeff (R := k))
        (Polynomial.eval₂ (tailEmb (PowerSeries k) n).toRingHom (X 0) f) =
      Polynomial.eval₂ (tailEmb k n).toRingHom (X 0)
        (f.map (MvPowerSeries.map (PowerSeries.constantCoeff (R := k)))) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPowerSeries.map_X]
  congr 1
  refine RingHom.ext fun g => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb]
  exact (MvPowerSeries.rename_map _ _ g).symm

theorem reductionPlus_rootCoeff {k : Type*} [Field k] {n : ℕ}
    (f : Polynomial (MvPowerSeries (Fin n) k)) (a : MvPowerSeries (Fin n) k)
    (ha : constantCoeff a = 0) (l : ℕ) :
    rootCoeff a (Polynomial.eval₂ (tailEmb k n).toRingHom (X 0) f) l =
      (Polynomial.taylor a f).coeff l := by
  unfold rootCoeff
  have h1 : rootShift a (Polynomial.eval₂ (tailEmb k n).toRingHom (X 0) f) =
      Polynomial.eval₂ (tailEmb k n).toRingHom (X 0 + tailEmb k n a) f := by
    have := Polynomial.hom_eval₂ f (tailEmb k n).toRingHom
      (rootShift a).toRingEquiv.toRingHom (X 0)
    refine this.trans ?_
    congr 1
    · refine RingHom.ext fun u => ?_
      exact rootShift_tailEmb a u
    · show rootShift a (X 0) = _
      rw [rootShift_X_zero, ha, map_zero, sub_zero]
  have h2 : MvPowerSeries.finSuccEquiv k n
      (Polynomial.eval₂ (tailEmb k n).toRingHom (X 0 + tailEmb k n a) f) =
      Polynomial.eval₂ PowerSeries.C (PowerSeries.X + PowerSeries.C a) f := by
    have := Polynomial.hom_eval₂ f (tailEmb k n).toRingHom
      (MvPowerSeries.finSuccEquiv k n).toRingEquiv.toRingHom (X 0 + tailEmb k n a)
    refine this.trans ?_
    congr 1
    · refine RingHom.ext fun u => ?_
      exact rootSplit_finSuccEquiv_tailEmb u
    · show MvPowerSeries.finSuccEquiv k n (X 0 + tailEmb k n a) = _
      rw [map_add, MvPowerSeries.finSuccEquiv_X_zero, rootSplit_finSuccEquiv_tailEmb]
  have h3 : Polynomial.eval₂ PowerSeries.C (PowerSeries.X + PowerSeries.C a) f =
      ((Polynomial.taylor a f : Polynomial (MvPowerSeries (Fin n) k)) :
        PowerSeries (MvPowerSeries (Fin n) k)) := by
    rw [Polynomial.taylor_apply, Polynomial.comp]
    have := Polynomial.hom_eval₂ f Polynomial.C
      (Polynomial.coeToPowerSeries.ringHom (R := MvPowerSeries (Fin n) k)) (Polynomial.X + Polynomial.C a)
    refine Eq.trans ?_ this.symm
    congr 1
    · refine RingHom.ext fun u => ?_
      simp
    · simp
  rw [h1, h2, h3, Polynomial.coeff_coe]

theorem reductionPlus_admissible (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1)
    (V : Centre (Fin (m + 1)) S.k) (a : S.Ser) (ha0 : constantCoeff a = 0) (w'' : Fin (m + 1) → ℝ)
    (hw'' : ∀ s, 0 ≤ w'' s) (μ : ℕ) (f : Polynomial S.Lam)
    (hf : (μ : ℝ≥0∞) ≤ (plusSetting S ct hint hnu).nuK
        (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (X 0) f))
    (hdom : (plusSetting S ct hint hnu).Dominates (reductionPlusCentre V a ha0 w'' hw'')) :
    ∃ V'' : Centre (Fin (m + 1)) S.k, V''.Y = V.Y ∧ V''.w = w'' ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ μ → (Polynomial.taylor a (f.map S.red)).coeff (μ - l) ∈ V''.ideal l := by
  set P := plusSetting S ct hint hnu with hP
  have hL : Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (X 0) f ∈ P.idealL μ := by
    apply Ideal.mem_comap.2
    apply reductionPlus_mem_ideal_of_value
    rw [ENNReal.ofReal_natCast]
    exact hf
  have hF : Polynomial.eval₂ (tailEmb S.k (m + 1)).toRingHom (X 0) (f.map S.red) ∈ P.Fbar μ := by
    have h := Ideal.mem_map_of_mem P.red hL
    have e := reductionPlus_red_eval₂ (k := S.k) (n := m + 1) f
    exact e ▸ h
  have hW := hdom μ (Nat.cast_nonneg _) hF
  have hv := reductionPlus_le_centreValuation _ (Nat.cast_nonneg _) hW
  let V'' : Centre (Fin (m + 1)) S.k := ⟨V.Y, w'', V.isParameters, hw''⟩
  have hiff := (rootSplit_le_centreValuation_iff V'' (reductionPlusCentre V a ha0 w'' hw'') ha0 1
    rfl rfl _ μ).1 hv
  refine ⟨V'', rfl, rfl, fun l hl1 hl => ?_⟩
  have h := hiff (μ - l)
  rw [reductionPlus_rootCoeff _ a ha0] at h
  apply reductionPlus_mem_ideal_of_le
  convert h using 2
  push_cast [Nat.cast_sub hl]
  ring

theorem reductionPlus_rootCoeff_rootHasse {K : Type*} [Field K] {n : ℕ}
    (a : MvPowerSeries (Fin n) K) (j l : ℕ) (G : MvPowerSeries (Fin (n + 1)) K) :
    rootCoeff a (rootHasse a j G) l = C ((l + j).choose j : K) * rootCoeff a G (l + j) := by
  classical
  unfold rootCoeff rootHasse
  rw [AlgEquiv.apply_symm_apply]
  ext e
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, coeff_hasseDeriv, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_coeff_finSuccEquiv]
  have hcons : Finsupp.cons l e + Finsupp.single 0 j = Finsupp.cons (l + j) e := by
    ext s
    refine Fin.cases ?_ (fun i => ?_) s
    · simp
    · simp
  rw [hcons]
  congr 1
  by_cases hj : j = 0
  · subst hj
    simp
  · rw [Finsupp.support_single_ne_zero _ hj, Finset.prod_singleton]
    simp

theorem reductionPlus_value_ev {K : Type*} [Field K] {n : ℕ} (C : Centre (Fin n) K)
    (ν : RealValuation (RootClosure (MvPowerSeries (Fin n) K)))
    (hν : ∀ u, ν (algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) u) = centreValuation C u)
    (θ : RootClosure (MvPowerSeries (Fin n) K)) (a : MvPowerSeries (Fin n) K)
    (ha0 : constantCoeff a = 0)
    (hθa : (1 : WithTop ℝ) < ν (θ - algebraMap _ _ a))
    (ev : MvPowerSeries (Fin (n + 1)) K →+* RootClosure (MvPowerSeries (Fin n) K))
    (hev1 : ∀ u, ev (tailEmb K n u) = algebraMap _ _ u) (hev2 : ev (X 0) = θ)
    (hev3 : ∀ g, 0 ≤ ν (ev g)) (G : MvPowerSeries (Fin (n + 1)) K) (a0 : ℝ)
    (h0 : centreValuation C (rootCoeff a G 0) = a0)
    (hl : ∀ l : ℕ, 1 ≤ l → ((a0 - l : ℝ) : WithTop ℝ) ≤ centreValuation C (rootCoeff a G l)) :
    ν (ev G) = a0 := by
  classical
  set Fq := MvPowerSeries.finSuccEquiv K n with hFq
  set H := Fq (rootShift a G) with hH
  set N : ℕ := ⌈a0⌉₊ + 1 with hN
  have hNa : a0 < N := by
    have := Nat.le_ceil a0
    rw [hN]
    push_cast
    linarith
  let Ψ : PowerSeries (MvPowerSeries (Fin n) K) →+* MvPowerSeries (Fin (n + 1)) K :=
    (rootShift a).symm.toRingEquiv.toRingHom.comp Fq.symm.toRingEquiv.toRingHom
  have hΨG : Ψ H = G := by
    show (rootShift a).symm (Fq.symm (Fq (rootShift a G))) = G
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  have hΨC : ∀ u, Ψ (PowerSeries.C u) = tailEmb K n u := by
    intro u
    have h1 : Fq.symm (PowerSeries.C u) = tailEmb K n u := by
      rw [AlgEquiv.symm_apply_eq]
      exact (rootSplit_finSuccEquiv_tailEmb u).symm
    show (rootShift a).symm (Fq.symm (PowerSeries.C u)) = _
    rw [h1, AlgEquiv.symm_apply_eq]
    exact (rootShift_tailEmb a u).symm
  have hΨX : Ψ PowerSeries.X = X 0 - tailEmb K n a := by
    have h1 : Fq.symm PowerSeries.X = X 0 := by
      rw [AlgEquiv.symm_apply_eq]
      exact (MvPowerSeries.finSuccEquiv_X_zero).symm
    show (rootShift a).symm (Fq.symm PowerSeries.X) = _
    rw [h1, AlgEquiv.symm_apply_eq]
    exact (rootShift_X_sub ha0).symm
  set y := θ - algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) a with hy
  have hevy : ev (X 0 - tailEmb K n a) = y := by rw [map_sub, hev2, hev1]
  have hpoly : ∀ q : Polynomial (MvPowerSeries (Fin n) K),
      ev (Ψ (q : PowerSeries (MvPowerSeries (Fin n) K))) =
        Polynomial.eval₂ (algebraMap _ (RootClosure (MvPowerSeries (Fin n) K))) y q := by
    intro q
    induction q using Polynomial.induction_on with
    | C u => rw [Polynomial.coe_C, hΨC, hev1, Polynomial.eval₂_C]
    | add q r hq hr => rw [Polynomial.coe_add, map_add, map_add, hq, hr, Polynomial.eval₂_add]
    | monomial k u _ =>
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_mul,
        map_mul, map_pow, map_pow, hΨC, hΨX, hev1, hevy, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
  have hdec := PowerSeries.eq_X_pow_mul_shift_add_trunc (N + 1) H
  set T := PowerSeries.mk fun i => PowerSeries.coeff (i + (N + 1)) H with hT
  have hsum : ev G = y ^ (N + 1) * ev (Ψ T) +
      ∑ l ∈ Finset.range (N + 1), algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) (rootCoeff a G l) * y ^ l := by
    conv_lhs => rw [← hΨG, hdec]
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hΨX, hevy, hpoly,
      Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt H N)]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hl)]
    rfl
  rw [Finset.sum_range_succ'] at hsum
  have hf0 : ν (algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) (rootCoeff a G 0) * y ^ 0) = a0 := by
    rw [pow_zero, mul_one, hν, h0]

  have hterm : ∀ (c' : MvPowerSeries (Fin n) K) (k : ℕ), 1 ≤ k →
      ((a0 - k : ℝ) : WithTop ℝ) ≤ centreValuation C c' →
      ((a0 : ℝ) : WithTop ℝ) < ν (algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) c' * y ^ k) := by
    intro c' k hk hc'
    by_cases hy0 : y = 0
    · rw [hy0, zero_pow (by omega), mul_zero, AddValuation.map_zero]
      exact WithTop.coe_lt_top _
    rw [AddValuation.map_mul, AddValuation.map_pow, hν]
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hy0)
    have hr1 : (1 : ℝ) < r := by
      have := hθa
      rw [← hr] at this
      exact_mod_cast this
    rw [← hr]
    by_cases hc0 : centreValuation C c' = ⊤
    · rw [hc0, WithTop.top_add]
      exact WithTop.coe_lt_top _
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hc0
    rw [← hs] at hc' ⊢
    rw [WithTop.coe_le_coe] at hc'
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_lt_coe, nsmul_eq_mul]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hrest : ((a0 : ℝ) : WithTop ℝ) <
      ν (y ^ (N + 1) * ev (Ψ T) + ∑ l ∈ Finset.range N,
        algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) (rootCoeff a G (l + 1)) * y ^ (l + 1)) := by
    apply AddValuation.map_lt_add
    · have he := hev3 (Ψ T)
      by_cases hy0 : y = 0
      · rw [hy0, zero_pow (Nat.succ_ne_zero N), zero_mul, AddValuation.map_zero]
        exact WithTop.coe_lt_top _
      rw [AddValuation.map_mul, AddValuation.map_pow]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hy0)
      have hr1 : (1 : ℝ) < r := by
        have := hθa
        rw [← hr] at this
        exact_mod_cast this
      rw [← hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
      refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right he)
      rw [WithTop.coe_lt_coe]
      push_cast
      nlinarith
    · apply AddValuation.map_lt_sum ν WithTop.coe_ne_top
      intro l _
      exact hterm _ (l + 1) (by omega) (by
        have := hl (l + 1) (by omega)
        push_cast at this ⊢
        exact this)
  rw [hsum]
  have : y ^ (N + 1) * ev (Ψ T) + (∑ l ∈ Finset.range N,
      algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) (rootCoeff a G (l + 1)) * y ^ (l + 1) + algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) (rootCoeff a G 0) * y ^ 0) =
      algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) (rootCoeff a G 0) * y ^ 0 + (y ^ (N + 1) * ev (Ψ T) + ∑ l ∈ Finset.range N,
        algebraMap _ (RootClosure (MvPowerSeries (Fin n) K)) (rootCoeff a G (l + 1)) * y ^ (l + 1)) := by ring
  rw [this, AddValuation.map_add_eq_of_lt_left ν (by rw [hf0]; exact hrest), hf0]

theorem reductionPlus_norm [Fact p.Prime] (S : Setting.{u} p (m + 1)) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (i : ι) (hint : IsIntegral (PowerSeries S.k) (constantCoeff (c i)))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff (c i) * y ≠ 1)
    (ev : RootClosure S.Ser → (MvPowerSeries (Fin (m + 2)) S.k →+* RootClosure S.Ser))
    (hev1 : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ∀ u, ev θ (tailEmb S.k (m + 1) u) = algebraMap _ _ u)
    (hev2 : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ev θ (X 0) = θ)
    (Gt : MvPowerSeries (Fin (m + 2)) (PowerSeries S.k)) (aP : ℝ) (haP : 0 ≤ aP)
    (hGt : ENNReal.ofReal aP ≤ (plusSetting S (c i) hint hnu).nuK Gt) :
    ∃ Nm : S.Lam, ENNReal.ofReal (F.deg * aP) ≤ S.nuK Nm ∧
      algebraMap S.Ser (RootClosure S.Ser) (S.red Nm) =
        ((((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots.map
          fun θ => ev θ (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) Gt)).prod := by
  exact reductionNorm_main S F hW c hadm i hint hnu ev hev1 hev2 Gt aP haP hGt

theorem reductionPlus_val_prod {E : Type*} [Field E] (ν : RealValuation E) (s : Multiset E)
    (g : E → E) (r : ℝ) (h : ∀ x ∈ s, ν (g x) = r) :
    ν ((s.map g).prod) = (((Multiset.card s : ℝ) * r : ℝ) : WithTop ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, AddValuation.map_mul,
      h x (Multiset.mem_cons_self x s), ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)),
      Multiset.card_cons, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

theorem reductionPlus_nonneg_aeval {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    (ν : RealValuation E) (hA : ∀ a : A, 0 ≤ ν (algebraMap A E a)) {θ : E} (hθ : IsIntegral A θ)
    (ρ : Polynomial A) : 0 ≤ ν (Polynomial.aeval θ ρ) := by
  apply RealValuation.nonneg_of_isIntegral ν hA
  induction ρ using Polynomial.induction_on with
  | C a => simpa using isIntegral_algebraMap
  | add p q hp hq => simpa using hp.add hq
  | monomial n a _ => simpa using (isIntegral_algebraMap (x := a)).mul (hθ.pow (n + 1))

theorem reductionPlus_exists_ev [Fact p.Prime] (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff ct * y ≠ 1)
    (fb : Polynomial S.Ser) (hWP : IsWeierstrassPoly fb) (θ : RootClosure S.Ser)
    (hθ : Polynomial.aeval θ fb = 0) :
    ∃ ev : MvPowerSeries (Fin (m + 2)) S.k →+* RootClosure S.Ser,
      (∀ u, ev (tailEmb S.k (m + 1) u) = algebraMap _ _ u) ∧ ev (X 0) = θ ∧
        ∀ g, ∃ ρ : Polynomial S.Ser, ev g = Polynomial.aeval θ ρ := by
  obtain ⟨ev, h⟩ := rootTest_exists_eval (plusSetting S ct hint hnu) 0 (map_zero _) fb hWP θ hθ
  refine ⟨ev, h.apply_embA, ?_, h.mem_adjoin⟩
  have e : (X 0 - (tailEmb S.k (m + 1)) 0 : MvPowerSeries (Fin (m + 2)) S.k) = X 0 := by
    rw [map_zero, sub_zero]
  rw [← e]
  exact h.apply_X_sub

theorem reductionPlus_dominates_core [Fact p.Prime] (S : Setting.{u} p (m + 1))
    (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff (c i)))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff (c i) * y ≠ 1)
    (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (a : S.Ser) (ha0 : MvPowerSeries.constantCoeff a = 0)
    (ha : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      (1 : WithTop ℝ) < ν (θ - algebraMap S.Ser (RootClosure S.Ser) a)) :
    (plusSetting S (c i) hint hnu).Dominates
      (reductionPlusCentre V a ha0 (fun s => V.w s + Z) fun s => add_nonneg (V.nonneg s) hZ) := by
  classical
  set P := plusSetting S (c i) hint hnu with hP
  set W := reductionPlusCentre V a ha0 (fun s => V.w s + Z) fun s => add_nonneg (V.nonneg s) hZ
    with hWdef
  set CZ := reductionShift V Z hZ with hCZ
  set E := RootClosure S.Ser
  set fb := (F.f i).map S.red with hfb
  set rts := (fb.map (algebraMap S.Ser E)).roots with hrts
  intro t ht Q0 hQ0
  set Q : MvPowerSeries (Fin (m + 2)) S.k := Q0 with hQdef
  have hQ : Q ∈ P.Fbar t := hQ0
  by_contra hQW

  have hnot : ¬ ((t : WithTop ℝ) ≤ centreValuation W Q) := fun h =>
    hQW (reductionPlus_mem_ideal_of_le W h)
  rw [rootSplit_le_centreValuation_iff CZ W ha0 1 rfl rfl Q t] at hnot
  push Not at hnot
  obtain ⟨l0, hl0⟩ := hnot
  set L := (Finset.range (⌈t⌉₊ + 1)).filter
    (fun l : ℕ => centreValuation CZ (rootCoeff a Q l) < ((t - l * 1 : ℝ) : WithTop ℝ)) with hL
  have hval0 : ∀ l, (0 : WithTop ℝ) ≤ centreValuation CZ (rootCoeff a Q l) :=
    fun l => rootSplit_centreValuation_nonneg CZ _
  have hl0L : l0 ∈ L := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hl0⟩
    have h1 := lt_of_le_of_lt (hval0 l0) hl0
    have h2 : (l0 : ℝ) < t := by
      rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at h1
      linarith
    have h3 : (l0 : ℝ) < ⌈t⌉₊ + 1 := lt_of_lt_of_le h2 ((Nat.le_ceil t).trans (by linarith))
    exact_mod_cast h3
  have hfinL : ∀ l ∈ L, centreValuation CZ (rootCoeff a Q l) ≠ ⊤ := fun l hl =>
    ne_top_of_lt (Finset.mem_filter.1 hl).2
  have hreal : ∀ l ∈ L, ∃ r : ℝ, centreValuation CZ (rootCoeff a Q l) = r := fun l hl => by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hfinL l hl)
    exact ⟨r, hr.symm⟩
  choose! rv hrv using hreal
  obtain ⟨j, hjL, hjmin⟩ := Finset.exists_min_image L (fun l => rv l + l) ⟨l0, hl0L⟩
  set a0 : ℝ := rv j with ha0def
  have hja0 : centreValuation CZ (rootCoeff a Q j) = a0 := hrv j hjL
  have hjt : a0 + j < t := by
    have := (Finset.mem_filter.1 hjL).2
    rw [hja0, WithTop.coe_lt_coe] at this
    linarith
  have ha0nn : 0 ≤ a0 := by
    have := hval0 j
    rw [hja0] at this
    exact_mod_cast this
  have hmin : ∀ l : ℕ, ((a0 + j - l : ℝ) : WithTop ℝ) ≤ centreValuation CZ (rootCoeff a Q l) := by
    intro l
    by_cases hlL : l ∈ L
    · have h1 := hjmin l hlL
      rw [hrv l hlL, WithTop.coe_le_coe]
      linarith
    · by_cases hlr : l ∈ Finset.range (⌈t⌉₊ + 1)
      · have h1 : ¬ centreValuation CZ (rootCoeff a Q l) < ((t - l * 1 : ℝ) : WithTop ℝ) :=
          fun h => hlL (Finset.mem_filter.2 ⟨hlr, h⟩)
        refine le_trans ?_ (not_lt.1 h1)
        rw [WithTop.coe_le_coe]
        linarith
      · refine le_trans ?_ (hval0 l)
        have : (⌈t⌉₊ + 1 : ℝ) ≤ l := by
          have := Finset.mem_range.not.1 hlr
          exact_mod_cast not_lt.1 this
        have h2 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
        exact_mod_cast (show a0 + j - l ≤ 0 by linarith)

  set G := rootHasse a j Q with hGdef
  have hG0 : centreValuation CZ (rootCoeff a G 0) = a0 := by
    rw [hGdef, reductionPlus_rootCoeff_rootHasse, zero_add, Nat.choose_self, Nat.cast_one, map_one,
      one_mul, hja0]
  have hGl : ∀ l : ℕ, 1 ≤ l → ((a0 - l : ℝ) : WithTop ℝ) ≤ centreValuation CZ (rootCoeff a G l) := by
    intro l _
    rw [hGdef, reductionPlus_rootCoeff_rootHasse, AddValuation.map_mul]
    have h1 := hmin (l + j)
    have h2 : (0 : WithTop ℝ) ≤ centreValuation CZ (C ((l + j).choose j : S.k)) :=
      rootSplit_centreValuation_nonneg CZ _
    calc ((a0 - l : ℝ) : WithTop ℝ) = ((a0 + j - ((l + j : ℕ) : ℝ) : ℝ) : WithTop ℝ) := by
          congr 1
          push_cast
          ring
      _ ≤ centreValuation CZ (rootCoeff a Q (l + j)) := h1
      _ ≤ _ := le_add_of_nonneg_left h2

  have hWP : IsWeierstrassPoly fb := by
    refine ⟨(F.monic i).map _, fun n hn => ?_⟩
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal]
    have hdeg : fb.natDegree = F.deg := by
      rw [hfb, (F.monic i).natDegree_map, F.natDegree_eq i]
    rw [hdeg] at hn
    have := congrArg (fun q => Polynomial.coeff q n) (hW i)
    simp only [MonicSystem.map_f, MonicSystem.map_deg, Polynomial.coeff_map,
      Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hn)] at this
    rw [hfb, Polynomial.coeff_map]
    exact this
  have hroot : ∀ θ ∈ rts, Polynomial.aeval θ fb = 0 := by
    intro θ hθ
    have := (Polynomial.mem_roots'.1 hθ).2
    rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at this
  let ev : E → (MvPowerSeries (Fin (m + 2)) S.k →+* E) := fun θ =>
    if h : Polynomial.aeval θ fb = 0 then
      (reductionPlus_exists_ev S (c i) hint hnu fb hWP θ h).choose
    else (algebraMap S.k E).comp MvPowerSeries.constantCoeff
  have hevR : ∀ θ ∈ rts, (∀ u, ev θ (tailEmb S.k (m + 1) u) = algebraMap _ _ u) ∧
      ev θ (X 0) = θ ∧ ∀ g, ∃ ρ : Polynomial S.Ser, ev θ g = Polynomial.aeval θ ρ := by
    intro θ hθ
    have h := hroot θ hθ
    have e : ev θ = (reductionPlus_exists_ev S (c i) hint hnu fb hWP θ h).choose := dif_pos h
    rw [e]
    exact (reductionPlus_exists_ev S (c i) hint hnu fb hWP θ h).choose_spec
  have hev1 : ∀ θ ∈ rts, ∀ u, ev θ (tailEmb S.k (m + 1) u) = algebraMap _ _ u :=
    fun θ hθ => (hevR θ hθ).1
  have hev2 : ∀ θ ∈ rts, ev θ (X 0) = θ := fun θ hθ => (hevR θ hθ).2.1
  have hA : ∀ u : S.Ser, 0 ≤ ν (algebraMap S.Ser E u) := fun u => by
    rw [hν]
    exact rootSplit_centreValuation_nonneg CZ u
  have hev3 : ∀ θ ∈ rts, ∀ g, 0 ≤ ν (ev θ g) := by
    intro θ hθ g
    obtain ⟨ρ, hρ⟩ := (hevR θ hθ).2.2 g
    rw [hρ]
    have hint' : IsIntegral S.Ser θ := ⟨fb, (F.monic i).map _, by
      rw [← Polynomial.aeval_def]; exact hroot θ hθ⟩
    exact reductionPlus_nonneg_aeval ν hA hint' ρ
  have hvalG : ∀ θ ∈ rts, ν (ev θ G) = a0 := fun θ hθ =>
    reductionPlus_value_ev CZ ν hν θ a ha0 (ha θ hθ) (ev θ) (hev1 θ hθ) (hev2 θ hθ) (hev3 θ hθ) G a0
      hG0 hGl

  have hcard : Multiset.card rts = F.deg := by
    have hs : (fb.map (algebraMap S.Ser E)).Splits := IsAlgClosed.splits _
    have hfbm : fb.Monic := (F.monic i).map _
    rw [hrts, ← hs.natDegree_eq_card_roots, hfbm.natDegree_map, hfb,
      (F.monic i).natDegree_map, F.natDegree_eq i]
  have hrne : rts ≠ 0 := by
    intro h0
    have := hcard
    rw [h0, Multiset.card_zero] at this
    exact F.deg_pos.ne this
  obtain ⟨θ0, hθ0⟩ := Multiset.exists_mem_of_ne_zero hrne
  have hGne : G ≠ 0 := by
    intro hG
    have := hvalG θ0 hθ0
    rw [hG, map_zero, AddValuation.map_zero] at this
    exact WithTop.top_ne_coe this

  have hwP : ∀ s, 0 < P.centre.w s := by
    intro s
    refine Fin.cases ?_ (fun s' => ?_) s
    · show (0 : ℝ) < (Fin.cons 1 S.centre.w : Fin (m + 2) → ℝ) 0
      simp
    · show (0 : ℝ) < (Fin.cons 1 S.centre.w : Fin (m + 2) → ℝ) s'.succ
      rw [Fin.cons_succ]
      exact hw s'
  have hubQ : ENNReal.ofReal t ≤ P.ubar Q := by
    rw [ENNReal.ofReal_eq_coe_nnreal ht]
    exact le_iSup₂ (f := fun (b : NNReal) (_ : Q ∈ P.Fbar b) => (b : ℝ≥0∞)) ⟨t, ht⟩ hQ
  have hubG : ENNReal.ofReal (t - j) ≤ P.ubar G := by
    have hT : IsParameters (fun s => (rootShift a).symm (X s)) :=
      (isParameters_iff_isStraightenable _).2 ⟨rootShift a, fun s => by simp⟩
    have h1 := P.ubar_le_ubar_hasseDeriv hT (rootShift a).symm (fun s => rfl)
      (Finsupp.single 0 j) Q
    have e : P.maxWeight = 1 := reductionPlus_maxWeight S (c i) hint hnu hadm.1
    have h1' : P.ubar Q ≤ P.ubar G + ENNReal.ofReal j := by
      calc P.ubar Q ≤ _ := h1
        _ = P.ubar G + ENNReal.ofReal j := by
          simp only [e, Finsupp.degree_single, one_mul]
          rfl
    have h2 : ENNReal.ofReal t ≤ P.ubar G + ENNReal.ofReal j := hubQ.trans h1'
    rw [ENNReal.ofReal_sub _ (Nat.cast_nonneg j)]
    exact tsub_le_iff_right.2 h2
  obtain ⟨Gt, hGtred, hGtnu⟩ := P.exists_lift_nuK_eq_ubar hwP hGne
  have haP : 0 ≤ t - j := by linarith
  obtain ⟨Nm, hNm, hNmeq⟩ := reductionPlus_norm S F hW c hadm i hint hnu ev hev1 hev2 Gt (t - j) haP
    (by rw [hGtnu]; exact hubG)

  have hlow : (((F.deg * (t - j) : ℝ)) : WithTop ℝ) ≤
      ν (algebraMap S.Ser E (S.red Nm)) := by
    rw [hν]
    have h1 : S.io Nm ∈ S.centre.ideal (F.deg * (t - j)) := reductionPlus_mem_ideal_of_value _ hNm
    have h2 : S.red Nm ∈ S.Fbar (F.deg * (t - j)) := Ideal.mem_map_of_mem S.red h1
    have hnn : 0 ≤ (F.deg : ℝ) * (t - j) := mul_nonneg (Nat.cast_nonneg _) haP
    have h3 := hV _ hnn h2
    have h4 := V.ideal_mono_of_le CZ rfl (fun s => le_add_of_nonneg_right hZ) _ h3
    exact reductionPlus_le_centreValuation CZ hnn h4

  have hGtred' : MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) Gt = G := hGtred
  rw [hNmeq, hGtred', reductionPlus_val_prod ν rts (fun θ => ev θ G) a0 hvalG, hcard,
    WithTop.coe_le_coe] at hlow
  have hdeg : (0 : ℝ) < F.deg := by exact_mod_cast F.deg_pos
  have : t - j ≤ a0 := le_of_mul_le_mul_left hlow hdeg
  linarith

theorem reductionPlus_dominates [Fact p.Prime] (S : Setting.{u} p (m + 1))
    (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι)
    (hint : IsIntegral (PowerSeries S.k) (constantCoeff (c i)))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff (c i) * y ≠ 1)
    (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (a : S.Ser) (ha0 : MvPowerSeries.constantCoeff a = 0)
    (ha : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      (1 : WithTop ℝ) < ν (θ - algebraMap S.Ser (RootClosure S.Ser) a))
    (hnuf : (F.deg : ℝ≥0∞) ≤ (plusSetting S (c i) hint hnu).nuK
        (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (X 0) (F.f i))) :
    (plusSetting S (c i) hint hnu).Dominates
        (reductionPlusCentre V a ha0 (fun s => V.w s + Z) fun s => add_nonneg (V.nonneg s) hZ) ∧
      (plusSetting S (c i) hint hnu).Dominates
        (reductionPlusCentre V a ha0 (fun s => min (V.w s + Z) 1)
          fun s => le_min (add_nonneg (V.nonneg s) hZ) zero_le_one) ∧
      ∃ V'' : Centre (Fin (m + 1)) S.k, V''.Y = V.Y ∧ V''.w = (fun s => min (V.w s + Z) 1) ∧
        ∀ l : ℕ, 1 ≤ l → l ≤ F.deg →
          (Polynomial.taylor a ((F.f i).map S.red)).coeff (F.deg - l) ∈ V''.ideal l := by
  have h1 := reductionPlus_dominates_core S hw F hW c hadm i hint hnu V hV Z hZ ν hν a ha0 ha
  have h2 := reductionPlus_dominates_cap S (c i) hint hnu hadm.1 V a ha0 Z hZ h1
  exact ⟨h1, h2, reductionPlus_admissible S (c i) hint hnu V a ha0 _ _ F.deg (F.f i) hnuf h2⟩

end MonicSystem

end LargeCharacteristic

end
