import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.LimitLemma.GraphLemma
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.SeriesDescent
import LargeCharacteristic.FormalInverseFunction
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma MvPowerSeries Polynomial
open scoped ENNReal NNReal

universe u

theorem reductionRoots_toWithTop_nonneg (x : ℝ≥0∞) : 0 ≤ centreValuation_toWithTop x := by
  induction x using ENNReal.recTopCoe with
  | top => rw [centreValuation_toWithTop_top]; exact le_top
  | coe x =>
    rw [centreValuation_toWithTop_coe]
    exact_mod_cast x.2

theorem reductionRoots_toWithTop_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    centreValuation_toWithTop x ≠ ⊤ := by
  lift x to ℝ≥0 using hx
  rw [centreValuation_toWithTop_coe]
  exact WithTop.coe_ne_top

theorem reductionRoots_le_toWithTop_iff {a : ℝ} (_ha : 0 ≤ a) (x : ℝ≥0∞) :
    (a : WithTop ℝ) ≤ centreValuation_toWithTop x ↔ ENNReal.ofReal a ≤ x := by
  induction x using ENNReal.recTopCoe with
  | top => simp [centreValuation_toWithTop_top]
  | coe x =>
    rw [centreValuation_toWithTop_coe, WithTop.coe_le_coe,
      ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]

theorem reductionRoots_toWithTop_ofReal {a : ℝ} (ha : 0 ≤ a) :
    centreValuation_toWithTop (ENNReal.ofReal a) = (a : WithTop ℝ) := by
  rw [ENNReal.ofReal, centreValuation_toWithTop_coe, Real.coe_toNNReal a ha]

variable {σ k : Type*} [Fintype σ] [Field k]

theorem reductionRoots_centreValuation_nonneg (C : Centre σ k) (g : MvPowerSeries σ k) :
    0 ≤ centreValuation C g :=
  reductionRoots_toWithTop_nonneg _

theorem reductionRoots_centreValuation_ne_top (C : Centre σ k) {g : MvPowerSeries σ k}
    (hg : g ≠ 0) : centreValuation C g ≠ ⊤ :=
  reductionRoots_toWithTop_ne_top (C.value_ne_top hg)

theorem reductionRoots_le_weight_of_le {C : Centre σ k}
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k}
    (hφ : ∀ s, φ (C.Y s) = X s) {g : MvPowerSeries σ k} {s : ℝ}
    (hs : (s : WithTop ℝ) ≤ centreValuation C g) {b : σ →₀ ℕ} (hb : coeff b (φ g) ≠ 0) :
    s ≤ exponentWeight C.w b := by
  have hw : 0 ≤ exponentWeight C.w b :=
    Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg t)
  have h1 : C.value g ≤ ENNReal.ofReal (exponentWeight C.w b) := by
    rw [C.value_eq_iInf hφ]
    exact iInf₂_le b hb
  have h2 := hs.trans (centreValuation_toWithTop_monotone h1)
  rw [reductionRoots_toWithTop_ofReal hw] at h2
  exact_mod_cast h2

theorem reductionRoots_le_of_le_weight {C : Centre σ k}
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k}
    (hφ : ∀ s, φ (C.Y s) = X s) {g : MvPowerSeries σ k} {s : ℝ}
    (hs : ∀ b : σ →₀ ℕ, coeff b (φ g) ≠ 0 → s ≤ exponentWeight C.w b) :
    (s : WithTop ℝ) ≤ centreValuation C g := by
  by_cases hs0 : s ≤ 0
  · exact (WithTop.coe_le_coe.2 hs0).trans (reductionRoots_centreValuation_nonneg C g)
  push Not at hs0
  rw [centreValuation_apply, reductionRoots_le_toWithTop_iff hs0.le, C.value_eq_iInf hφ]
  exact le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal (hs b hb)

theorem reductionRoots_add_le_shift (V : Centre σ k) (Z : ℝ) (hZ : 0 ≤ Z) (O : Centre σ k)
    (hOY : O.Y = V.Y) (hOw : ∀ s, O.w s = 1) (g : MvPowerSeries σ k) (s t : ℝ)
    (hs : (s : WithTop ℝ) ≤ centreValuation V g) (ht : (t : WithTop ℝ) ≤ centreValuation O g) :
    ((s + Z * t : ℝ) : WithTop ℝ) ≤ centreValuation (reductionShift V Z hZ) g := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
  have hφO : ∀ s, φ (O.Y s) = X s := fun s => by rw [hOY]; exact hφ s
  refine reductionRoots_le_of_le_weight (C := reductionShift V Z hZ) hφ fun b hb => ?_
  have h1 := reductionRoots_le_weight_of_le hφ hs hb
  have h2 := reductionRoots_le_weight_of_le hφO ht hb
  have hsplit : exponentWeight (reductionShift V Z hZ).w b =
      exponentWeight V.w b + Z * exponentWeight O.w b := by
    simp only [exponentWeight, reductionShift, hOw, mul_add, Finset.sum_add_distrib, mul_one,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  nlinarith

theorem reductionRoots_coeff_eval₂ {k : Type*} [Field k] {m : ℕ}
    (P : Polynomial (MvPowerSeries (Fin (m + 1)) k)) (j : ℕ) (β : Fin (m + 1) →₀ ℕ) :
    coeff (Finsupp.single 0 j + Finsupp.embDomain (Fin.succEmb (m + 1)) β)
      (P.eval₂ (tailEmb k (m + 1)).toRingHom (X 0)) = coeff β (P.coeff j) := by
  classical
  set d : Fin (m + 2) →₀ ℕ := Finsupp.single 0 j + Finsupp.embDomain (Fin.succEmb (m + 1)) β
    with hd
  have hemb0 : Finsupp.embDomain (Fin.succEmb (m + 1)) β 0 = 0 := by
    refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
    rintro ⟨t, ht⟩
    exact Fin.succ_ne_zero t ht
  have hd0 : d 0 = j := by simp [hd, hemb0]
  have hterm : ∀ n, coeff d ((tailEmb k (m + 1)).toRingHom (P.coeff n) * X 0 ^ n) =
      if n = j then coeff β (P.coeff n) else 0 := by
    intro n
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial, mul_one]
    split_ifs with hle hnj hnj
    · subst hnj
      have : d - Finsupp.single 0 n = Finsupp.embDomain (Fin.succEmb (m + 1)) β := by
        rw [hd, add_tsub_cancel_left]
      rw [this]
      exact coeff_embDomain_rename (Fin.succEmb (m + 1)) _ _
    · refine coeff_rename_eq_zero _ _ ?_
      rintro ⟨x, hx⟩
      have h1 : (Finsupp.mapDomain Fin.succ x : Fin (m + 2) →₀ ℕ) 0 =
          ((d - Finsupp.single 0 n : Fin (m + 2) →₀ ℕ) : Fin (m + 2) → ℕ) 0 := by rw [hx]
      rw [Finsupp.mapDomain_of_notMem_range] at h1
      · have hn : n ≤ j := by
          have := hle 0
          simpa [hd0] using this
        rw [Finsupp.tsub_apply, hd0, Finsupp.single_eq_same] at h1
        omega
      · rintro ⟨t, ht⟩
        exact Fin.succ_ne_zero t ht
    · exfalso
      apply hle
      rw [hnj, hd]
      exact le_self_add
    · rfl
  rw [Polynomial.eval₂_eq_sum_range, map_sum]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range, not_lt] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem reductionRoots_order_coeff_ge {k : Type*} [Field k] {m : ℕ}
    (P : Polynomial (MvPowerSeries (Fin (m + 1)) k)) (d : ℕ)
    (hP : (d : ℕ∞) ≤ seriesOrder (P.eval₂ (tailEmb k (m + 1)).toRingHom (X 0))) (j : ℕ) :
    ((d - j : ℕ) : ℕ∞) ≤ seriesOrder (P.coeff j) := by
  refine MvPowerSeries.le_order fun β hβ => ?_
  rw [← reductionRoots_coeff_eval₂]
  refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hP)
  have hdeg : (Finsupp.single 0 j + Finsupp.embDomain (Fin.succEmb (m + 1)) β).degree =
      j + β.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    have h0 : Finsupp.embDomain (Fin.succEmb (m + 1)) β 0 = 0 := by
      refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
      rintro ⟨t, ht⟩
      exact Fin.succ_ne_zero t ht
    have hs : ∀ t : Fin (m + 1),
        Finsupp.embDomain (Fin.succEmb (m + 1)) β t.succ = β t := fun t =>
      Finsupp.embDomain_apply_self (Fin.succEmb (m + 1)) β t
    simp [h0, hs, Fin.succ_ne_zero]
  rw [hdeg]
  have : (β.degree : ℕ∞) < ((d - j : ℕ) : ℕ∞) := hβ
  have h2 : β.degree < d - j := by exact_mod_cast this
  exact_mod_cast (by omega : j + β.degree < d)

variable {p : ℕ}

theorem reductionRoots_nuLow_le {n : ℕ} (S : Setting.{u} p n) {V : Centre (Fin n) S.k}
    (hV : S.Dominates V) (e : S.Lam) :
    centreValuation S.centre (S.io e) ≤ centreValuation V (S.red e) := by
  rw [centreValuation_apply, centreValuation_apply]
  refine centreValuation_toWithTop_monotone ?_
  show (⨆ (a : ℝ≥0) (_ : S.io e ∈ S.centre.ideal a), (a : ℝ≥0∞)) ≤ V.value (S.red e)
  refine iSup₂_le fun a ha => ?_
  have h1 : e ∈ S.idealL a := ha
  have h2 : S.red e ∈ S.Fbar a := Ideal.mem_map_of_mem _ h1
  exact V.le_value (hV a a.2 h2)

theorem reductionRoots_red_surjective {n : ℕ} (S : Setting.{u} p n) :
    Function.Surjective S.red := fun g =>
  ⟨MvPowerSeries.map (PowerSeries.C (R := S.k)) g, by
    ext b
    simp [Setting.red]⟩

theorem reductionRoots_le_ordValue {n : ℕ} {k : Type*} [Field k] (O : Centre (Fin n) k)
    (hOw : ∀ s, O.w s = 1) {g : MvPowerSeries (Fin n) k} {d : ℕ}
    (hg : (d : ℕ∞) ≤ seriesOrder g) : ((d : ℝ) : WithTop ℝ) ≤ centreValuation O g := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable O.Y).1 O.isParameters
  have h1 : φ g ∈ seriesMaximalIdeal (Fin n) k ^ d :=
    FormalInverseFunction.algEquiv_mem_pow φ ((le_seriesOrder_iff_mem_pow g d).1 hg)
  have h2 := (le_seriesOrder_iff_mem_pow (φ g) d).2 h1
  refine reductionRoots_le_of_le_weight hφ fun b hb => ?_
  have h3 : ¬ ((b.degree : ℕ∞) < seriesOrder (φ g)) := fun h =>
    hb (MvPowerSeries.coeff_of_lt_order h)
  have h4 : d ≤ b.degree := by
    have := not_lt.1 h3
    exact_mod_cast h2.trans this
  have h5 : exponentWeight O.w b = (b.degree : ℝ) := by
    rw [Finsupp.degree_eq_sum]
    simp [exponentWeight, hOw]
  rw [h5]
  exact_mod_cast h4

theorem reductionRoots_order_ge {m : ℕ} (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → MvPowerSeries.constantCoeff ct * y ≠ 1)
    (f : Polynomial S.Lam) (hf : f.Monic) (μ : ℕ) (hdeg : f.natDegree = μ)
    (hmax : (plusSetting S ct hint hnu).maxWeight = 1)
    (hnuK : (μ : ℝ≥0∞) ≤ (plusSetting S ct hint hnu).nuK
      (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (MvPowerSeries.X 0) f)) :
    (μ : ℕ∞) ≤ seriesOrder ((f.map S.red).eval₂ (tailEmb S.k (m + 1)).toRingHom (X 0)) := by
  set Sp := plusSetting S ct hint hnu with hSp
  set g := Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (MvPowerSeries.X 0) f
    with hg
  set h := (f.map S.red).eval₂ (tailEmb S.k (m + 1)).toRingHom (X 0) with hh
  have hred : Sp.red g = h := by
    show MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) g = h
    rw [hg, Polynomial.hom_eval₂, hh, Polynomial.eval₂_map]
    have hcomp : (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) :
        MvPowerSeries (Fin (m + 2)) (PowerSeries S.k) →+* MvPowerSeries (Fin (m + 2)) S.k).comp
          (tailEmb (PowerSeries S.k) (m + 1)).toRingHom =
        (tailEmb S.k (m + 1)).toRingHom.comp S.red := by
      ext1 x
      show MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k))
          (MvPowerSeries.rename Fin.succ x) =
        MvPowerSeries.rename Fin.succ (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) x)
      exact (MvPowerSeries.rename_map _ _ _).symm
    have hX : (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) :
        MvPowerSeries (Fin (m + 2)) (PowerSeries S.k) →+* MvPowerSeries (Fin (m + 2)) S.k)
          (MvPowerSeries.X 0) = X 0 := MvPowerSeries.map_X _ _
    rw [hcomp, hX]
  have hmem : Sp.io g ∈ Sp.centre.ideal μ :=
    SeriesDescent.mem_ideal_of_le_value _ (by rw [ENNReal.ofReal_natCast]; exact hnuK)
  have hF : Sp.red g ∈ Sp.Fbar (μ : ℝ≥0) := Ideal.mem_map_of_mem _ hmem
  have hub : (μ : ℝ≥0∞) ≤ Sp.ubar h := by
    rw [← hred]
    exact le_iSup₂ (f := fun (a : ℝ≥0) (_ : Sp.red g ∈ Sp.Fbar a) => (a : ℝ≥0∞)) (μ : ℝ≥0) hF
  have hne : h ≠ 0 := by
    intro h0
    have := reductionRoots_coeff_eval₂ (f.map S.red) μ 0
    rw [← hh, h0, map_zero, Polynomial.coeff_map, ← hdeg, hf.coeff_natDegree, map_one,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_one] at this
    exact zero_ne_one this
  have hb := Sp.ubar_le_maxWeight_mul_order hne
  rw [hmax, one_mul] at hb
  have h1 := hub.trans hb
  rw [ENNReal.ofReal_natCast, Nat.cast_le] at h1
  have htop : seriesOrder h ≠ ⊤ := by
    rw [ne_eq, MvPowerSeries.order_eq_top_iff]
    exact hne
  rw [← ENat.natCast_toNat htop]
  exact_mod_cast h1

theorem reductionRoots_exists_index {K : Type*} [Field K] [IsAlgClosed K] (P : K[X]) (hP : P.Monic)
    {r : ℕ} (hr : P.natDegree = r) :
    ∃ th : Fin r → K, P = ∏ a, (Polynomial.X - Polynomial.C (th a)) ∧ ∀ θ ∈ P.roots, ∃ a, th a = θ := by
  have hl : P.roots.toList.length = r := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hr]
  subst hl
  refine ⟨fun (a : Fin P.roots.toList.length) => P.roots.toList[a.1], ?_, fun θ hθ => ?_⟩
  · have h1 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
      IsAlgClosed.card_roots_eq_natDegree
    conv_lhs => rw [← h1]
    have h2 : (Multiset.map (fun a => Polynomial.X - Polynomial.C a) P.roots).prod =
        (P.roots.toList.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [h2]
    exact (Fin.prod_univ_fun_getElem _ _).symm
  · have hmem : θ ∈ P.roots.toList := Multiset.mem_toList.2 hθ
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨a, ha⟩, rfl⟩

def reductionRoots_ordCentre {n : ℕ} {k : Type*} [Field k] (V : Centre (Fin n) k) :
    Centre (Fin n) k :=
  ⟨V.Y, fun _ => 1, V.isParameters, fun _ => zero_le_one⟩

def reductionRoots_rootSetting {m : ℕ} (S : Setting.{u} p (m + 1))
    (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V) (Z : ℝ) (hZ : 0 ≤ Z) (ct : S.BB) :
    RootSetting S.Ser S.Lam S.BB where
  red := S.red
  red_surjective := reductionRoots_red_surjective S
  incl := S.io
  incl_injective := S.io_injective
  R := 1
  R_pos := zero_lt_one
  Z := Z
  Z_nonneg := hZ
  nuLow := centreValuation S.centre
  vb := centreValuation V
  ord := centreValuation (reductionRoots_ordCentre V)
  nu := centreValuation (reductionShift V Z hZ)
  vb_nonneg := reductionRoots_centreValuation_nonneg V
  ord_nonneg := reductionRoots_centreValuation_nonneg _
  nu_nonneg := reductionRoots_centreValuation_nonneg _
  vb_ne_top _ h := reductionRoots_centreValuation_ne_top V h
  ord_ne_top _ h := reductionRoots_centreValuation_ne_top _ h
  nu_ne_top _ h := reductionRoots_centreValuation_ne_top _ h
  nuLow_ne_top _ h := reductionRoots_centreValuation_ne_top _ h
  centre := ct
  nuLow_le_vb := reductionRoots_nuLow_le S hV
  add_le_nu a s t hs ht :=
    reductionRoots_add_le_shift V Z hZ (reductionRoots_ordCentre V) rfl (fun _ => rfl) a s t hs ht

theorem reductionRoots_close {m : ℕ} {ι : Type*} (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (i : ι)
    (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V) (Z : ℝ) (hZ : 0 ≤ Z)
    (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (hint : IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff (c i)))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → MvPowerSeries.constantCoeff (c i) * y ≠ 1)
    (hmax : (plusSetting S (c i) hint hnu).maxWeight = 1)
    (hnuK : (F.deg : ℝ≥0∞) ≤ (plusSetting S (c i) hint hnu).nuK
      (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (MvPowerSeries.X 0) (F.f i))) :
    ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ∀ θ' ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
        ((1 + Z : ℝ) : WithTop ℝ) ≤ ν (θ - θ') := by
  intro θ hθ θ' hθ'
  set RS := reductionRoots_rootSetting S V hV Z hZ (c i) with hRS
  have hmonic : (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).Monic :=
    ((F.monic i).map _).map _
  have hdeg : (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).natDegree =
      F.deg := by
    rw [((F.monic i).map _).natDegree_map, (F.monic i).natDegree_map, F.natDegree_eq i]
  obtain ⟨th, hth, hall⟩ := reductionRoots_exists_index _ hmonic hdeg

  have haW : (((F.deg : ℝ) * RS.R : ℝ) : WithTop ℝ) ≤ RS.nuKO (F.f i) := by
    show (((F.deg : ℝ) * 1 : ℝ) : WithTop ℝ) ≤
      rootGaussValue (centreValuation S.centre) (c i) 1 ((F.f i).map S.io)
    rw [le_rootGaussValue_iff]
    intro j
    by_cases hj : j < F.deg
    · have h1 := hadm.2 i (F.deg - j) (by omega) (by rw [MonicSystem.map_deg]; omega)
      simp only [MonicSystem.map_deg, MonicSystem.map_f] at h1
      rw [Nat.sub_sub_self hj.le] at h1
      have h2 : ENNReal.ofReal ((F.deg - j : ℕ) : ℝ) ≤ S.centre.value
          ((((F.f i).map S.io).comp (Polynomial.X + Polynomial.C (c i))).coeff j) := by
        rw [← Polynomial.taylor_apply, ENNReal.ofReal_natCast]
        have := S.centre.le_value (a := ((F.deg - j : ℕ) : ℝ≥0)) (by exact_mod_cast h1)
        exact_mod_cast this
      rw [centreValuation_apply]
      refine le_trans (le_of_eq ?_)
        ((reductionRoots_le_toWithTop_iff (Nat.cast_nonneg _) _).2 h2)
      rw [Nat.cast_sub hj.le]
      congr 1
      ring
    · refine le_trans ?_ (reductionRoots_centreValuation_nonneg _ _)
      have : ((F.deg : ℝ) * 1 - (j : ℝ) * 1) ≤ 0 := by
        have : (F.deg : ℝ) ≤ j := by exact_mod_cast not_lt.1 hj
        linarith
      exact_mod_cast this

  have hord := reductionRoots_order_ge S (c i) hint hnu (F.f i) (F.monic i) F.deg
    (F.natDegree_eq i) hmax hnuK
  have hoW : (((F.deg : ℕ) : ℝ) : WithTop ℝ) ≤ RS.Ord (RS.redPoly (F.f i)) := by
    show (((F.deg : ℕ) : ℝ) : WithTop ℝ) ≤
      rootGaussValue (centreValuation (reductionRoots_ordCentre V)) 0 1 ((F.f i).map S.red)
    rw [le_rootGaussValue_iff]
    intro j
    have hc : ((F.f i).map S.red).comp (Polynomial.X + Polynomial.C 0) = (F.f i).map S.red := by
      rw [map_zero, add_zero, Polynomial.comp_X]
    rw [hc]
    have h1 := reductionRoots_order_coeff_ge _ F.deg hord j
    have h2 := reductionRoots_le_ordValue (reductionRoots_ordCentre V) (fun _ => rfl) h1
    refine le_trans ?_ h2
    have : (F.deg : ℝ) - (j : ℝ) * 1 ≤ ((F.deg - j : ℕ) : ℝ) := by
      rcases le_or_gt j F.deg with hj | hj
      · rw [Nat.cast_sub hj]; linarith
      · have : (F.deg : ℝ) < j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ ((F.deg - j : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    exact_mod_cast this
  have hnuExt : RS.IsNuExtension ν := hν
  have hthR : (RS.redPoly (F.f i)).map (algebraMap S.Ser (RootClosure S.Ser)) =
      ∏ a, (Polynomial.X - Polynomial.C (th a)) := hth
  obtain ⟨a, rfl⟩ := hall θ hθ
  obtain ⟨b, rfl⟩ := hall θ' hθ'
  by_cases hab : a = b
  · subst hab
    rw [sub_self, AddValuation.map_zero]
    exact le_top
  · have := RS.le_nuHat_sub_roots (F.f i) (F.monic i) (F.natDegree_eq i) th hthR ν hnuExt haW
      hoW a b hab
    exact this

end MonicSystem

end LargeCharacteristic

end
