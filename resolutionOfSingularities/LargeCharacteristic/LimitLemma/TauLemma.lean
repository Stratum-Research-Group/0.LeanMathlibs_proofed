import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.LimitLemma.CentreValuation
import LargeCharacteristic.LimitLemma.GaussValueFacts
import LargeCharacteristic.TaylorExistence
import LargeCharacteristic.Foundations.Hasse
import LargeCharacteristic.Foundations.ValuationInitialForm
import LargeCharacteristic.Foundations.ValuationConjugate

noncomputable section

universe uF

namespace LargeCharacteristic

open scoped ENNReal

variable {k σ : Type*} [Field k] [Fintype σ]

structure TauDerivation (k σ : Type*) [Field k] [Fintype σ] (om : σ → ℝ) where

  tr : MvPowerSeries σ k →+* PowerSeries (MvPowerSeries σ k)

  shift : ℝ
  shift_nonneg : 0 ≤ shift
  constantCoeff_tr : ∀ g, PowerSeries.constantCoeff (tr g) = g
  coeff_tr_eq_zero : ∀ (l : ℕ) (g : MvPowerSeries σ k) (β : σ →₀ ℕ),
    (∀ β' : σ →₀ ℕ, exponentWeight om β' = exponentWeight om β + l * shift →
      MvPowerSeries.coeff β' g = 0) →
    MvPowerSeries.coeff β (PowerSeries.coeff l (tr g)) = 0

theorem tauDerivation_exists_shift (om : σ → ℝ) (hom : ∀ s, 0 ≤ om s) (i : σ) :
    ∃ D : TauDerivation k σ om, D.shift = om i ∧
      (∀ c : k, D.tr (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c)) ∧
      (∀ j, j ≠ i → D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j)) ∧
      D.tr (MvPowerSeries.X i) = PowerSeries.C (MvPowerSeries.X i) + PowerSeries.X := by
  classical
  let d : ℕ → MvPowerSeries σ k → MvPowerSeries σ k := fun l g =>
    hasseDeriv (Finsupp.single i l) g
  have hcoeff : ∀ l (g : MvPowerSeries σ k) (α : σ →₀ ℕ), MvPowerSeries.coeff α (d l g) =
      ((α i + l).choose l : k) * MvPowerSeries.coeff (α + Finsupp.single i l) g := by
    intro l g α
    simp only [d, coeff_hasseDeriv]
    congr 1
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · rw [Finsupp.support_single_ne_zero _ hl.ne', Finset.prod_singleton,
        Finsupp.single_eq_same]
  have hd0 : ∀ g, d 0 g = g := by
    intro g
    ext α
    rw [hcoeff]
    simp
  have hdzero : ∀ l, d l 0 = 0 := by
    intro l
    ext α
    rw [hcoeff]
    simp
  have hdmul : ∀ l f g, d l (f * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal l, d x.1 f * d x.2 g := by
    intro l f g
    simp only [d]
    rw [hasseDeriv_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    rfl
  have hdadd : ∀ l f g, d l (f + g) = d l f + d l g := fun l f g => hasseDeriv_add _ _ _
  have hdC : ∀ l (c : k), d l (MvPowerSeries.C c) = if l = 0 then MvPowerSeries.C c else 0 := by
    intro l c
    split_ifs with hl
    · rw [hl, hd0]
    · ext α
      rw [hcoeff, MvPowerSeries.coeff_C, if_neg, mul_zero]
      · simp
      · intro h
        have := congrArg (fun f => f i) h
        simp at this
        omega
  have hdX : ∀ l j, d l (MvPowerSeries.X j) =
      if l = 0 then MvPowerSeries.X j else if j = i ∧ l = 1 then 1 else 0 := by
    intro l j
    split_ifs with h0 h1
    · rw [h0, hd0]
    · obtain ⟨rfl, rfl⟩ := h1
      ext α
      rw [hcoeff, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one]
      by_cases hα : α = 0
      · subst hα
        simp
      · rw [if_neg, if_neg hα, mul_zero]
        intro h
        apply hα
        have := congrArg (fun f => f - Finsupp.single j 1) h
        simpa using this
    · ext α
      rw [hcoeff, MvPowerSeries.coeff_X, MvPowerSeries.coeff_zero, if_neg, mul_zero]
      intro h
      have hi := congrArg (fun f => f i) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
      by_cases hji : j = i
      · subst hji
        rw [Finsupp.single_eq_same] at hi
        exact h1 ⟨rfl, by omega⟩
      · rw [Finsupp.single_eq_of_ne (Ne.symm hji)] at hi
        omega
  let tr : MvPowerSeries σ k →+* PowerSeries (MvPowerSeries σ k) :=
    { toFun := fun g => PowerSeries.mk fun l => d l g
      map_one' := by
        refine PowerSeries.ext fun l => ?_
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, ← map_one MvPowerSeries.C, hdC]
      map_mul' := fun f g => by
        refine PowerSeries.ext fun l => ?_
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, hdmul]
        simp only [PowerSeries.coeff_mk]
      map_zero' := by
        refine PowerSeries.ext fun l => ?_
        rw [PowerSeries.coeff_mk, hdzero, map_zero]
      map_add' := fun f g => by
        refine PowerSeries.ext fun l => ?_
        rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hdadd] }
  have htr : ∀ g l, PowerSeries.coeff l (tr g) = d l g := fun g l => by
    show PowerSeries.coeff l (PowerSeries.mk fun l => d l g) = d l g
    exact PowerSeries.coeff_mk _ _
  have hc0 : ∀ g, PowerSeries.constantCoeff (tr g) = g := fun g => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, htr, hd0]
  have hwt : ∀ (β : σ →₀ ℕ) (l : ℕ), exponentWeight om (β + Finsupp.single i l) =
      exponentWeight om β + l * om i := by
    intro β l
    rw [exponentWeight_add]
    congr 1
    unfold exponentWeight
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hs
      rw [Finsupp.single_eq_of_ne hs, Nat.cast_zero, zero_mul]
    · simp
  have hcz : ∀ (l : ℕ) (g : MvPowerSeries σ k) (β : σ →₀ ℕ),
      (∀ β' : σ →₀ ℕ, exponentWeight om β' = exponentWeight om β + l * om i →
        MvPowerSeries.coeff β' g = 0) →
      MvPowerSeries.coeff β (PowerSeries.coeff l (tr g)) = 0 := by
    intro l g β h
    rw [htr, hcoeff, h (β + Finsupp.single i l) (hwt β l), mul_zero]
  let D : TauDerivation k σ om :=
    { tr := tr, shift := om i, shift_nonneg := hom i, constantCoeff_tr := hc0,
      coeff_tr_eq_zero := hcz }
  refine ⟨D, rfl, fun c => ?_, fun j hj => ?_, ?_⟩
  · refine PowerSeries.ext fun l => ?_
    show PowerSeries.coeff l (tr (MvPowerSeries.C c)) = _
    rw [htr, hdC, PowerSeries.coeff_C]
  · refine PowerSeries.ext fun l => ?_
    show PowerSeries.coeff l (tr (MvPowerSeries.X j)) = _
    rw [htr, hdX, PowerSeries.coeff_C]
    simp [hj]
  · refine PowerSeries.ext fun l => ?_
    show PowerSeries.coeff l (tr (MvPowerSeries.X i)) = _
    rw [htr, hdX, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases l with _ | _ | l <;> simp

theorem tauDerivation_exists_taylor {p : ℕ} [Fact p.Prime] [CharP k p] {ι : Type*} {b : ι → k}
    (hb : IsPBasis p b) (i₀ : ι) (om : σ → ℝ) :
    ∃ D : TauDerivation k σ om, D.shift = 0 ∧
      (∀ c : k, D.tr (MvPowerSeries.C c) = PowerSeries.mk fun l =>
        MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
          (taylorMap b {i₀} c))) ∧
      ∀ j, D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j) := by
  classical
  set e : ({i₀} : Set ι) := ⟨i₀, Set.mem_singleton i₀⟩ with he
  set T := taylorMap b {i₀} with hTdef
  have hT : IsTaylorMap b {i₀} id T := taylorMap_isTaylorMap_of_isPBasis hb {i₀}
  let Dl : ℕ → k → k := fun l c => MvPowerSeries.coeff (Finsupp.single e l) (T c)
  have hD0 : ∀ c, Dl 0 c = c := by
    intro c
    simp only [Dl, Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hT.constantCoeff_apply c
  have hDadd : ∀ l x y, Dl l (x + y) = Dl l x + Dl l y := by
    intro l x y
    simp only [Dl, map_add]
  have hDzero : ∀ l, Dl l 0 = 0 := by
    intro l
    simp only [Dl, map_zero]
  have hDsum : ∀ l (s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) (f : (σ →₀ ℕ) × (σ →₀ ℕ) → k),
      Dl l (∑ x ∈ s, f x) = ∑ x ∈ s, Dl l (f x) := by
    intro l s f
    show MvPowerSeries.coeff _ (T (∑ x ∈ s, f x)) = ∑ x ∈ s, MvPowerSeries.coeff _ (T (f x))
    rw [map_sum, map_sum]
  have hDmul : ∀ l x y, Dl l (x * y) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal l, Dl q.1 x * Dl q.2 y := by
    intro l x y
    simp only [Dl, map_mul]
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    rfl
  have hDone : ∀ l, Dl l 1 = if l = 0 then 1 else 0 := by
    intro l
    simp only [Dl, map_one, MvPowerSeries.coeff_one]
    by_cases hl : l = 0
    · simp [hl]
    · rw [if_neg, if_neg hl]
      intro h
      exact hl (by simpa using congrArg (fun f => f e) h)
  let dl : ℕ → MvPowerSeries σ k → MvPowerSeries σ k := fun l g β => Dl l (MvPowerSeries.coeff β g)
  have hdl : ∀ l g β, MvPowerSeries.coeff β (dl l g) = Dl l (MvPowerSeries.coeff β g) :=
    fun _ _ _ => rfl
  let tr : MvPowerSeries σ k →+* PowerSeries (MvPowerSeries σ k) :=
    { toFun := fun g => PowerSeries.mk fun l => dl l g
      map_one' := by
        refine PowerSeries.ext fun l => ?_
        refine MvPowerSeries.ext fun β => ?_
        rw [PowerSeries.coeff_mk, hdl]
        by_cases hβ : β = 0 <;> by_cases hl : l = 0 <;>
          simp [hβ, hl, hDone, hDzero, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
      map_mul' := fun f g => by
        refine PowerSeries.ext fun l => ?_
        refine MvPowerSeries.ext fun β => ?_
        rw [PowerSeries.coeff_mk, hdl, MvPowerSeries.coeff_mul, hDsum, PowerSeries.coeff_mul,
          map_sum]
        simp only [hDmul, PowerSeries.coeff_mk, MvPowerSeries.coeff_mul, hdl]
        rw [Finset.sum_comm]
      map_zero' := by
        refine PowerSeries.ext fun l => ?_
        refine MvPowerSeries.ext fun β => ?_
        rw [PowerSeries.coeff_mk, hdl, map_zero, map_zero, hDzero, map_zero]
      map_add' := fun f g => by
        refine PowerSeries.ext fun l => ?_
        refine MvPowerSeries.ext fun β => ?_
        rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_add,
          hdl, hdl, hdl, map_add, hDadd] }
  have htr : ∀ g l, PowerSeries.coeff l (tr g) = dl l g := fun g l => by
    show PowerSeries.coeff l (PowerSeries.mk fun l => dl l g) = dl l g
    exact PowerSeries.coeff_mk _ _
  have hc0 : ∀ g, PowerSeries.constantCoeff (tr g) = g := fun g => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, htr]
    refine MvPowerSeries.ext fun β => ?_
    rw [hdl, hD0]
  have hcz : ∀ (l : ℕ) (g : MvPowerSeries σ k) (β : σ →₀ ℕ),
      (∀ β' : σ →₀ ℕ, exponentWeight om β' = exponentWeight om β + l * 0 →
        MvPowerSeries.coeff β' g = 0) →
      MvPowerSeries.coeff β (PowerSeries.coeff l (tr g)) = 0 := by
    intro l g β h
    rw [htr, hdl, h β (by simp), hDzero]
  let D : TauDerivation k σ om :=
    { tr := tr, shift := 0, shift_nonneg := le_rfl, constantCoeff_tr := hc0,
      coeff_tr_eq_zero := hcz }
  refine ⟨D, rfl, fun c => ?_, fun j => ?_⟩
  · refine PowerSeries.ext fun l => ?_
    refine MvPowerSeries.ext fun β => ?_
    show MvPowerSeries.coeff β (PowerSeries.coeff l (tr (MvPowerSeries.C c))) = _
    rw [htr, hdl, PowerSeries.coeff_mk, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
    split_ifs
    · rfl
    · exact hDzero l
  · refine PowerSeries.ext fun l => ?_
    refine MvPowerSeries.ext fun β => ?_
    show MvPowerSeries.coeff β (PowerSeries.coeff l (tr (MvPowerSeries.X j))) = _
    rw [htr, hdl, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
    by_cases h1 : β = Finsupp.single j 1 <;> by_cases h2 : l = 0 <;>
      simp [h1, h2, hDone, hDzero, MvPowerSeries.coeff_X]

namespace TauDerivation

def conj {om : σ → ℝ} (D : TauDerivation k σ om)
    (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) :
    MvPowerSeries σ k →+* PowerSeries (MvPowerSeries σ k) :=
  (PowerSeries.map φ.symm.toRingHom).comp (D.tr.comp φ.toRingHom)

theorem le_centreValuation_coeff (C : Centre σ k) (D : TauDerivation k σ C.w)
    (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (hφ : ∀ i, φ (C.Y i) = MvPowerSeries.X i)
    (g : MvPowerSeries σ k) (a : ℝ) (l : ℕ) (ha : (a : WithTop ℝ) ≤ centreValuation C g) :
    ((a - l * D.shift : ℝ) : WithTop ℝ) ≤
      centreValuation C (PowerSeries.coeff l (D.conj φ g)) := by
  classical
  have hnn : ∀ h, (0 : WithTop ℝ) ≤ centreValuation C h := fun h => by
    rw [centreValuation_apply, ← centreValuation_toWithTop_zero]
    exact centreValuation_toWithTop_monotone bot_le
  have key : ∀ (c : ℝ) (h : MvPowerSeries σ k), 0 ≤ c →
      ((c : WithTop ℝ) ≤ centreValuation C h ↔
        ∀ b : σ →₀ ℕ, MvPowerSeries.coeff b (φ h) ≠ 0 → c ≤ exponentWeight C.w b) := by
    intro c h hc
    rw [centreValuation_apply, C.value_eq_iInf hφ h]
    have e : (c : WithTop ℝ) = centreValuation_toWithTop (ENNReal.ofReal c) := by
      rw [ENNReal.ofReal, centreValuation_toWithTop_coe, Real.coe_toNNReal _ hc]
    rw [e]
    constructor
    · intro H b hb
      have refl : ∀ x y : ENNReal, centreValuation_toWithTop x ≤ centreValuation_toWithTop y →
          x ≤ y := by
        intro x y hxy
        induction x using ENNReal.recTopCoe with
        | top =>
          induction y using ENNReal.recTopCoe with
          | top => exact le_rfl
          | coe y =>
            rw [centreValuation_toWithTop_top, centreValuation_toWithTop_coe] at hxy
            exact absurd hxy (by simp)
        | coe x =>
          induction y using ENNReal.recTopCoe with
          | top => exact le_top
          | coe y =>
            rw [centreValuation_toWithTop_coe, centreValuation_toWithTop_coe,
              WithTop.coe_le_coe] at hxy
            exact_mod_cast hxy
      have H' := refl _ _ H
      have := (le_iInf₂_iff.mp H') b hb
      exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun s _ =>
        mul_nonneg (Nat.cast_nonneg _) (C.nonneg s))).mp this
    · intro H
      refine centreValuation_toWithTop_monotone (le_iInf₂ fun b hb => ?_)
      exact ENNReal.ofReal_le_ofReal (H b hb)
  by_cases hc : a - l * D.shift ≤ 0
  · exact le_trans (WithTop.coe_le_coe.mpr hc) (hnn _)
  push Not at hc
  have hpos : 0 ≤ a := by nlinarith [D.shift_nonneg, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hg := (key a g hpos).mp ha
  refine (key _ _ hc.le).mpr fun b hb => ?_
  have hφd : φ (PowerSeries.coeff l (D.conj φ g)) = PowerSeries.coeff l (D.tr (φ g)) := by
    simp [TauDerivation.conj, PowerSeries.coeff_map]
  rw [hφd] at hb
  by_contra hlt
  push Not at hlt
  apply hb
  refine D.coeff_tr_eq_zero l (φ g) b fun β' hβ' => ?_
  by_contra hne
  have := hg β' hne
  linarith

end TauDerivation

theorem tauDerivation_exists_tauValuation {A' : Type*} [CommRing A'] [IsDomain A']
    (nuHat : RealValuation A') (hnn : ∀ a, 0 ≤ nuHat a) (hfin : ∀ a, a ≠ 0 → nuHat a ≠ ⊤)
    (t : ℝ) (ht : 0 < t) :
    ∃ V : RealValuation (PowerSeries A'), (∀ (G : PowerSeries A') (a : ℝ),
      (a : WithTop ℝ) ≤ V G ↔ ∀ l : ℕ, ((a - l * t : ℝ) : WithTop ℝ) ≤ nuHat (PowerSeries.coeff l G)) ∧
      ∀ G, G ≠ 0 → V G ≠ ⊤ := by
  classical
  have hsub : ∀ (x : WithTop ℝ) (a c : ℝ),
      ((a - c : ℝ) : WithTop ℝ) ≤ x ↔ (a : WithTop ℝ) ≤ x + (c : WithTop ℝ) := by
    intro x a c
    induction x using WithTop.recTopCoe with
    | top => simp
    | coe x =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
      constructor <;> intro h <;> linarith
  have hle : ∀ x y : WithTop ℝ, (∀ a : ℝ, (a : WithTop ℝ) ≤ x → (a : WithTop ℝ) ≤ y) → x ≤ y := by
    intro x y h
    induction y using WithTop.recTopCoe with
    | top => exact le_top
    | coe y =>
      induction x using WithTop.recTopCoe with
      | top =>
        have := h (y + 1) le_top
        rw [WithTop.coe_le_coe] at this
        linarith
      | coe x => exact h x le_rfl
  let val : PowerSeries A' → ℕ → WithTop ℝ := fun G l =>
    nuHat (PowerSeries.coeff l G) + (((l : ℝ) * t : ℝ) : WithTop ℝ)
  have hval0 : ∀ G l, (0 : WithTop ℝ) ≤ val G l := fun G l =>
    add_nonneg (hnn _) (WithTop.coe_nonneg.mpr (mul_nonneg (Nat.cast_nonneg l) ht.le))
  have hexmin : ∀ G : PowerSeries A', G ≠ 0 → ∃ l0, ∀ l, val G l0 ≤ val G l := by
    intro G hG
    obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n G ≠ 0 := by
      by_contra h
      push Not at h
      exact hG (PowerSeries.ext fun n => by simpa using h n)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hfin _ hn)
    have hr0 : 0 ≤ r := by
      have := hnn (PowerSeries.coeff n G)
      rw [← hr] at this
      exact_mod_cast this
    set M := ⌈(r + n * t) / t⌉₊ with hM
    have hnM : n ≤ M := by
      have : (n : ℝ) ≤ (r + n * t) / t := by
        rw [le_div_iff₀ ht]
        linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    obtain ⟨l0, -, hl0⟩ := (Finset.range (M + 1)).exists_min_image (val G)
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnM)⟩
    refine ⟨l0, fun l => ?_⟩
    by_cases hl : l ∈ Finset.range (M + 1)
    · exact hl0 l hl
    · have h1 := hl0 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hnM))
      refine h1.trans ?_
      have hlM : (M : ℝ) + 1 ≤ l := by
        rw [Finset.mem_range, not_lt] at hl
        exact_mod_cast hl
      have hgt : r + n * t ≤ l * t := by
        have h2 : (r + n * t) / t ≤ M := Nat.le_ceil _
        rw [div_le_iff₀ ht] at h2
        nlinarith
      simp only [val, ← hr]
      calc ((r : WithTop ℝ) + (((n : ℝ) * t : ℝ) : WithTop ℝ))
          = (((r + n * t) : ℝ) : WithTop ℝ) := by rw [WithTop.coe_add]
        _ ≤ ((((l : ℝ) * t) : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hgt
        _ ≤ nuHat (PowerSeries.coeff l G) + (((l : ℝ) * t : ℝ) : WithTop ℝ) :=
          le_add_of_nonneg_left (hnn _)
  let f : PowerSeries A' → WithTop ℝ := fun G =>
    if hG : G = 0 then ⊤ else val G (Classical.choose (hexmin G hG))
  have hf2 : ∀ G l, f G ≤ val G l := by
    intro G l
    by_cases hG : G = 0
    · subst hG
      simp [f, val]
    · simp only [f, dif_neg hG]
      exact Classical.choose_spec (hexmin G hG) l
  have hfatt : ∀ G, G ≠ 0 → ∃ l, f G = val G l := fun G hG =>
    ⟨Classical.choose (hexmin G hG), by simp only [f, dif_neg hG]⟩
  have hf : ∀ G (a : ℝ), (a : WithTop ℝ) ≤ f G ↔ ∀ l, (a : WithTop ℝ) ≤ val G l := by
    intro G a
    constructor
    · intro h l
      exact h.trans (hf2 G l)
    · intro h
      by_cases hG : G = 0
      · subst hG
        simp [f]
      · obtain ⟨l, hl⟩ := hfatt G hG
        rw [hl]
        exact h l
  have hf0 : f 0 = ⊤ := by simp [f]
  have hfne : ∀ G, G ≠ 0 → f G ≠ ⊤ := by
    intro G hG
    obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n G ≠ 0 := by
      by_contra h
      push Not at h
      exact hG (PowerSeries.ext fun n => by simpa using h n)
    refine ne_top_of_le_ne_top ?_ (hf2 G n)
    exact WithTop.add_ne_top.mpr ⟨hfin _ hn, WithTop.coe_ne_top⟩
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → A') (c : WithTop ℝ),
      (∀ q ∈ s, c ≤ nuHat (F q)) → c ≤ nuHat (∑ q ∈ s, F q) := fun s F c h =>
    AddValuation.map_le_sum nuHat h
  let V : RealValuation (PowerSeries A') := AddValuation.of f hf0
    (by
      refine le_antisymm (hle _ _ fun a ha => ?_) (hle _ _ fun a ha => ?_)
      · have := ha.trans (hf2 1 0)
        simpa [val] using this
      · refine (hf 1 a).mpr fun l => ha.trans (hval0 1 l))
    (fun G H => by
      refine hle _ _ fun a ha => (hf (G + H) a).mpr fun l => ?_
      have hG := (hf G a).mp (ha.trans (min_le_left _ _)) l
      have hH := (hf H a).mp (ha.trans (min_le_right _ _)) l
      simp only [val, map_add] at hG hH ⊢
      calc (a : WithTop ℝ) ≤ min (nuHat (PowerSeries.coeff l G) + (((l : ℝ) * t : ℝ) : WithTop ℝ))
            (nuHat (PowerSeries.coeff l H) + (((l : ℝ) * t : ℝ) : WithTop ℝ)) := le_min hG hH
        _ = min (nuHat (PowerSeries.coeff l G)) (nuHat (PowerSeries.coeff l H)) +
            (((l : ℝ) * t : ℝ) : WithTop ℝ) := min_add_add_right _ _ _
        _ ≤ _ := by gcongr; exact AddValuation.map_add nuHat _ _)
    (fun G H => by
      by_cases hG : G = 0
      · subst hG
        simp [hf0]
      by_cases hH : H = 0
      · subst hH
        simp [hf0]
      obtain ⟨m1, hm1⟩ := WithTop.ne_top_iff_exists.mp (hfne G hG)
      obtain ⟨m2, hm2⟩ := WithTop.ne_top_iff_exists.mp (hfne H hH)
      have hP1 : ∃ l, val G l = f G := (hfatt G hG).imp fun _ h => h.symm
      have hP2 : ∃ l, val H l = f H := (hfatt H hH).imp fun _ h => h.symm
      set l1 := Nat.find hP1 with hl1def
      set l2 := Nat.find hP2 with hl2def
      have hl1 : val G l1 = f G := Nat.find_spec hP1
      have hl2 : val H l2 = f H := Nat.find_spec hP2
      have hl1' : ∀ i < l1, f G < val G i := fun i hi =>
        lt_of_le_of_ne (hf2 G i) (fun h => Nat.find_min hP1 hi h.symm)
      have hl2' : ∀ i < l2, f H < val H i := fun i hi =>
        lt_of_le_of_ne (hf2 H i) (fun h => Nat.find_min hP2 hi h.symm)
      have hreal : ∀ (x : WithTop ℝ) (c m : ℝ), x + ((c : ℝ) : WithTop ℝ) = (m : WithTop ℝ) →
          x = ((m - c : ℝ) : WithTop ℝ) := by
        intro x c m h
        induction x using WithTop.recTopCoe with
        | top => simp at h
        | coe x =>
          rw [← WithTop.coe_add, WithTop.coe_inj] at h
          rw [WithTop.coe_inj]
          linarith
      have e1 : nuHat (PowerSeries.coeff l1 G) = ((m1 - l1 * t : ℝ) : WithTop ℝ) :=
        hreal _ _ _ (hl1.trans hm1.symm)
      have e2 : nuHat (PowerSeries.coeff l2 H) = ((m2 - l2 * t : ℝ) : WithTop ℝ) :=
        hreal _ _ _ (hl2.trans hm2.symm)
      have hstrict : ∀ (x y : WithTop ℝ) (a b c d : ℝ), (a : WithTop ℝ) < x + (c : WithTop ℝ) →
          (b : WithTop ℝ) ≤ y + (d : WithTop ℝ) →
          ((a - c + (b - d) : ℝ) : WithTop ℝ) < x + y := by
        intro x y a b c d hx hy
        induction x using WithTop.recTopCoe with
        | top =>
          rw [top_add]
          exact WithTop.coe_lt_top _
        | coe x =>
          induction y using WithTop.recTopCoe with
          | top =>
            rw [add_top]
            exact WithTop.coe_lt_top _
          | coe y =>
            rw [← WithTop.coe_add, WithTop.coe_lt_coe] at hx ⊢
            rw [← WithTop.coe_add, WithTop.coe_le_coe] at hy
            linarith
      have key : nuHat (PowerSeries.coeff (l1 + l2) (G * H)) =
          nuHat (PowerSeries.coeff l1 G) + nuHat (PowerSeries.coeff l2 H) := by
        have hmem : (l1, l2) ∈ Finset.HasAntidiagonal.antidiagonal (l1 + l2) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
        rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem,
          AddValuation.map_add_eq_of_lt_left, AddValuation.map_mul]
        rw [AddValuation.map_mul, e1, e2, ← WithTop.coe_add]
        refine AddValuation.map_lt_sum nuHat WithTop.coe_ne_top fun q hq => ?_
        obtain ⟨hqne, hqmem⟩ := Finset.mem_erase.mp hq
        have hqs : q.1 + q.2 = l1 + l2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hqmem
        rw [AddValuation.map_mul]
        have hq1 : q.1 ≠ l1 := by
          intro h
          apply hqne
          ext
          · exact h
          · simp only
            omega
        have hqs' : (q.1 : ℝ) + q.2 = l1 + l2 := by exact_mod_cast hqs
        rcases lt_or_gt_of_ne hq1 with h | h
        · have hx := hl1' q.1 h
          have hy := hf2 H q.2
          simp only [val] at hx hy
          rw [← hm1] at hx
          rw [← hm2] at hy
          have := hstrict _ _ _ _ _ _ hx hy
          convert this using 2
          nlinarith
        · have hq2 : q.2 < l2 := by omega
          have hx := hf2 G q.1
          have hy := hl2' q.2 hq2
          simp only [val] at hx hy
          rw [← hm1] at hx
          rw [← hm2] at hy
          have := hstrict _ _ _ _ _ _ hy hx
          rw [add_comm (nuHat _)]
          convert this using 2
          nlinarith
      apply le_antisymm
      · calc f (G * H) ≤ val (G * H) (l1 + l2) := hf2 _ _
          _ = val G l1 + val H l2 := by
            simp only [val]
            rw [key, Nat.cast_add, add_mul, WithTop.coe_add]
            abel
          _ = f G + f H := by rw [hl1, hl2]
      · refine hle _ _ fun a ha => (hf (G * H) a).mpr fun l => ?_
        simp only [val]
        rw [← hsub, PowerSeries.coeff_mul]
        refine AddValuation.map_le_sum nuHat fun q hq => ?_
        rw [AddValuation.map_mul, hsub]
        have h1 := ha.trans (add_le_add (hf2 G q.1) (hf2 H q.2))
        have hq' : q.1 + q.2 = l := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        refine h1.trans (le_of_eq ?_)
        simp only [val]
        rw [← hq', Nat.cast_add, add_mul, WithTop.coe_add]
        abel)
  refine ⟨V, fun G a => ?_, fun G hG => hfne G hG⟩
  show (a : WithTop ℝ) ≤ f G ↔ _
  rw [hf]
  refine forall_congr' fun l => ?_
  rw [hsub]

theorem tauDerivation_exists_extension (C : Centre σ k) (hC : ∀ s, 0 < C.w s)
    (D : TauDerivation k σ C.w)
    (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (hφ : ∀ i, φ (C.Y i) = MvPowerSeries.X i)
    (ze : ℝ) (hze : 0 < ze)
    (nuHat : RealValuation (RootClosure (MvPowerSeries σ k)))
    (hnuHat : ∀ g, nuHat (algebraMap (MvPowerSeries σ k) _ g) = centreValuation C g)
    {r : ℕ} (W : Polynomial (MvPowerSeries σ k)) (hW : W.Monic)
    (th : Fin r → RootClosure (MvPowerSeries σ k))
    (hth : W.map (algebraMap _ (RootClosure (MvPowerSeries σ k))) =
      ∏ a, (Polynomial.X - Polynomial.C (th a)))
    (A' : Subalgebra (MvPowerSeries σ k) (RootClosure (MvPowerSeries σ k)))
    (hA' : A' = Algebra.adjoin (MvPowerSeries σ k) (Set.range th))
    (E : IntermediateField (FractionRing (MvPowerSeries σ k)) (RootClosure (MvPowerSeries σ k)))
    (hE : E = IntermediateField.adjoin (FractionRing (MvPowerSeries σ k)) (Set.range th))
    (V : RealValuation (RootClosure (PowerSeries A')))
    (hV : ∀ (G : PowerSeries A') (a : ℝ),
      (a : WithTop ℝ) ≤ V (algebraMap (PowerSeries A') _ G) ↔
        ∀ l : ℕ, ((a - l * (D.shift + ze) : ℝ) : WithTop ℝ) ≤
          nuHat ((PowerSeries.coeff l G : A') : RootClosure (MvPowerSeries σ k))) :
    ∃ ψ : E →+* RootClosure (PowerSeries A'),
      (∀ g : MvPowerSeries σ k, ψ (algebraMap (MvPowerSeries σ k) E g) =
        algebraMap (PowerSeries A') _
          (PowerSeries.map (algebraMap (MvPowerSeries σ k) A') (D.conj φ g))) ∧
      (∀ u : E, V (ψ u) = nuHat u) ∧
      ∀ a, ∃ u : E, (u : RootClosure (MvPowerSeries σ k)) = th a ∧
        (W.map ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
          ((PowerSeries.map (algebraMap (MvPowerSeries σ k) A')).comp (D.conj φ)))).eval (ψ u) = 0 := by
  classical
  subst hE
  set K := FractionRing (MvPowerSeries σ k)
  set T : MvPowerSeries σ k →+* RootClosure (PowerSeries A') :=
    (algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
      ((PowerSeries.map (algebraMap (MvPowerSeries σ k) A')).comp (D.conj φ)) with hTdef

  have hconj0 : ∀ g, PowerSeries.constantCoeff (D.conj φ g) = g := by
    intro g
    show PowerSeries.constantCoeff (PowerSeries.map φ.symm.toRingHom (D.tr (φ g))) = g
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, D.constantCoeff_tr]
    exact φ.symm_apply_apply g
  have hAL : Function.Injective (algebraMap (MvPowerSeries σ k) (RootClosure (MvPowerSeries σ k))) := by
    rw [IsScalarTower.algebraMap_eq (MvPowerSeries σ k) K]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective _ K)
  have hAA' : Function.Injective (algebraMap (MvPowerSeries σ k) A') := by
    intro x y hxy
    apply hAL
    have := congrArg (fun z : A' => (z : RootClosure (MvPowerSeries σ k))) hxy
    simpa using this
  have hPΩ : Function.Injective (algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))) := by
    rw [IsScalarTower.algebraMap_eq (PowerSeries A') (FractionRing (PowerSeries A'))]
    exact (algebraMap (FractionRing (PowerSeries A')) (RootClosure (PowerSeries A'))).injective.comp
      (IsFractionRing.injective (PowerSeries A') (FractionRing (PowerSeries A')))
  have hTinj : Function.Injective T := by
    intro x y hxy
    have h1 := hPΩ hxy
    have h2 := congrArg PowerSeries.constantCoeff h1
    simp only [RingHom.comp_apply] at h2
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hconj0, hconj0] at h2
    exact hAA' h2

  let TK : K →+* RootClosure (PowerSeries A') := IsFractionRing.lift hTinj
  have hTK : ∀ g, TK (algebraMap (MvPowerSeries σ k) K g) = T g := fun g =>
    IsFractionRing.lift_algebraMap hTinj g
  letI : Algebra K (RootClosure (PowerSeries A')) := TK.toAlgebra
  have hroot : ∀ a, Polynomial.eval (th a)
      (W.map (algebraMap (MvPowerSeries σ k) (RootClosure (MvPowerSeries σ k)))) = 0 := by
    intro a
    rw [hth, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
  have hintA : ∀ a, IsIntegral (MvPowerSeries σ k) (th a) := fun a =>
    ⟨W, hW, by rw [← Polynomial.eval_map]; exact hroot a⟩
  have hintK : ∀ x ∈ Set.range th, IsIntegral K x := by
    rintro _ ⟨a, rfl⟩
    exact (hintA a).tower_top
  have _ : Algebra.IsAlgebraic K (IntermediateField.adjoin K (Set.range th)) :=
    IntermediateField.isAlgebraic_adjoin hintK
  have _ : FiniteDimensional K (IntermediateField.adjoin K (Set.range th)) :=
    IntermediateField.finiteDimensional_adjoin hintK
  let ψ0 : IntermediateField.adjoin K (Set.range th) →ₐ[K] RootClosure (PowerSeries A') :=
    IsAlgClosed.lift
  have hψ0A : ∀ g, ψ0 (algebraMap (MvPowerSeries σ k) (IntermediateField.adjoin K (Set.range th)) g)
      = T g := by
    intro g
    rw [IsScalarTower.algebraMap_apply (MvPowerSeries σ k) K, AlgHom.commutes,
      RingHom.algebraMap_toAlgebra, hTK]

  have _ : Normal K (IntermediateField.adjoin K (Set.range th)) := by
    set pK : Polynomial K := W.map (algebraMap (MvPowerSeries σ k) K) with hpK
    have hmapL : pK.map (algebraMap K (RootClosure (MvPowerSeries σ k))) =
        ∏ a, (Polynomial.X - Polynomial.C (th a)) := by
      rw [hpK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hth]
    have hrs : pK.rootSet (RootClosure (MvPowerSeries σ k)) = Set.range th := by
      ext x
      rw [Polynomial.mem_rootSet, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmapL,
        Polynomial.eval_prod]
      constructor
      · rintro ⟨-, hx⟩
        obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp hx
        exact ⟨a, by simpa [sub_eq_zero, eq_comm] using ha⟩
      · rintro ⟨a, rfl⟩
        refine ⟨?_, Finset.prod_eq_zero (Finset.mem_univ a) (by simp)⟩
        intro h0
        have := congrArg (Polynomial.map (algebraMap K (RootClosure (MvPowerSeries σ k)))) h0
        rw [hmapL, Polynomial.map_zero] at this
        exact (Finset.prod_ne_zero_iff.mpr fun b _ => Polynomial.X_sub_C_ne_zero (th b)) this
    have hsplit : (pK.map (algebraMap K (RootClosure (MvPowerSeries σ k)))).Splits :=
      IsAlgClosed.splits _
    have := IntermediateField.adjoin_rootSet_isSplittingField hsplit
    rw [hrs] at this
    exact Normal.of_isSplittingField pK
  have hle : ∀ x y : WithTop ℝ, (∀ a : ℝ, (a : WithTop ℝ) ≤ x → (a : WithTop ℝ) ≤ y) → x ≤ y := by
    intro x y h
    induction y using WithTop.recTopCoe with
    | top => exact le_top
    | coe y =>
      induction x using WithTop.recTopCoe with
      | top =>
        have := h (y + 1) le_top
        rw [WithTop.coe_le_coe] at this
        linarith
      | coe x => exact h x le_rfl

  have hνT : ∀ g, V (T g) = centreValuation C g := by
    intro g
    have hc : ∀ l, ((PowerSeries.coeff l (PowerSeries.map (algebraMap (MvPowerSeries σ k) A')
        (D.conj φ g)) : A') : RootClosure (MvPowerSeries σ k)) =
        algebraMap (MvPowerSeries σ k) _ (PowerSeries.coeff l (D.conj φ g)) := by
      intro l
      rw [PowerSeries.coeff_map]
      rfl
    have hiff : ∀ a : ℝ, ((a : WithTop ℝ) ≤ V (T g) ↔ (a : WithTop ℝ) ≤ centreValuation C g) := by
      intro a
      rw [show T g = algebraMap (PowerSeries A') _
        (PowerSeries.map (algebraMap (MvPowerSeries σ k) A') (D.conj φ g)) from rfl, hV]
      simp only [hc, hnuHat]
      constructor
      · intro h
        have := h 0
        rwa [Nat.cast_zero, zero_mul, sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          hconj0] at this
      · intro h l
        have h1 := TauDerivation.le_centreValuation_coeff C D φ hφ g a l h
        refine le_trans (WithTop.coe_le_coe.mpr ?_) h1
        nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    exact le_antisymm (hle _ _ fun a ha => (hiff a).mp ha) (hle _ _ fun a ha => (hiff a).mpr ha)

  let v1 : RealValuation (IntermediateField.adjoin K (Set.range th)) :=
    V.comap ψ0.toRingHom
  let v2 : RealValuation (IntermediateField.adjoin K (Set.range th)) :=
    nuHat.comap (IntermediateField.adjoin K (Set.range th)).val.toRingHom
  have hv1A : ∀ g, v1 (algebraMap _ (IntermediateField.adjoin K (Set.range th)) g) =
      centreValuation C g := fun g => by
    show V (ψ0 (algebraMap _ (IntermediateField.adjoin K (Set.range th)) g)) = _
    rw [hψ0A, hνT]
  have hv2A : ∀ g, v2 (algebraMap _ (IntermediateField.adjoin K (Set.range th)) g) =
      centreValuation C g := fun g => by
    rw [← hnuHat]
    rfl
  have hAE : Function.Injective
      (algebraMap (MvPowerSeries σ k) (IntermediateField.adjoin K (Set.range th))) := by
    intro x y hxy
    apply hAL
    have := congrArg (fun z : IntermediateField.adjoin K (Set.range th) =>
      (z : RootClosure (MvPowerSeries σ k))) hxy
    exact this
  have hK : ∀ x : K, v1 (algebraMap K _ x) = v2 (algebraMap K _ x) := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPowerSeries σ k) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbE : algebraMap (MvPowerSeries σ k) (IntermediateField.adjoin K (Set.range th)) b ≠ 0 :=
      fun h => hb0 (hAE (h.trans (map_zero _).symm))
    have hbK : algebraMap (MvPowerSeries σ k) K b ≠ 0 :=
      fun h => hb0 (IsFractionRing.injective _ K (h.trans (map_zero _).symm))
    have key : ∀ v : RealValuation (IntermediateField.adjoin K (Set.range th)),
        v (algebraMap K _ (algebraMap _ K a / algebraMap _ K b)) +
          v (algebraMap (MvPowerSeries σ k) _ b) = v (algebraMap (MvPowerSeries σ k) _ a) := by
      intro v
      rw [← AddValuation.map_mul, IsScalarTower.algebraMap_apply (MvPowerSeries σ k) K
        (IntermediateField.adjoin K (Set.range th)) b, ← map_mul, div_mul_cancel₀ _ hbK,
        ← IsScalarTower.algebraMap_apply]
    have h1 := key v1
    have h2 := key v2
    rw [hv1A, hv1A] at h1
    rw [hv2A, hv2A] at h2
    have hfin : centreValuation C b ≠ ⊤ := by
      rw [← hv2A]
      exact (AddValuation.ne_top_iff v2).mpr hbE
    exact WithTop.add_right_cancel hfin (h1.trans h2.symm)
  obtain ⟨σ', hσ'⟩ := RealValuation.exists_algEquiv_of_finiteDimensional v1 v2 hK
  refine ⟨ψ0.toRingHom.comp σ'.toRingEquiv.toRingHom, fun g => ?_, fun u => ?_, fun a => ?_⟩
  · show ψ0 (σ' (algebraMap _ (IntermediateField.adjoin K (Set.range th)) g)) = T g
    rw [IsScalarTower.algebraMap_apply (MvPowerSeries σ k) K
      (IntermediateField.adjoin K (Set.range th)), σ'.commutes,
      ← IsScalarTower.algebraMap_apply, hψ0A]
  · exact (hσ' u).symm
  · refine ⟨⟨th a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩, rfl, ?_⟩
    set ψ := ψ0.toRingHom.comp σ'.toRingEquiv.toRingHom with hψ
    have hψA : ψ.comp (algebraMap (MvPowerSeries σ k) (IntermediateField.adjoin K (Set.range th)))
        = T := by
      refine RingHom.ext fun g => ?_
      show ψ0 (σ' (algebraMap _ (IntermediateField.adjoin K (Set.range th)) g)) = T g
      rw [IsScalarTower.algebraMap_apply (MvPowerSeries σ k) K
        (IntermediateField.adjoin K (Set.range th)), σ'.commutes,
        ← IsScalarTower.algebraMap_apply, hψ0A]
    have hE0 : Polynomial.eval (⟨th a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩ :
        IntermediateField.adjoin K (Set.range th))
        (W.map (algebraMap (MvPowerSeries σ k) (IntermediateField.adjoin K (Set.range th)))) = 0 := by
      apply (IntermediateField.adjoin K (Set.range th)).val.injective
      rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
      rw [← hroot a, Polynomial.eval_map]
      rfl
    rw [← hψA, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, hE0,
      map_zero]

def tauDerivation_weightPart (om : σ → ℝ) (t a : ℝ) (P : Polynomial (MvPowerSeries σ k)) :
    Polynomial (MvPowerSeries σ k) := by
  classical
  exact ∑ i ∈ P.support, Polynomial.monomial i
    (fun β => if exponentWeight om β + i * t = a then MvPowerSeries.coeff β (P.coeff i) else 0 :
      MvPowerSeries σ k)

private theorem TauLemma.centreValuation_nonneg (C : Centre σ k) (h : MvPowerSeries σ k) :
    (0 : WithTop ℝ) ≤ centreValuation C h := by
  rw [centreValuation_apply, ← centreValuation_toWithTop_zero]
  exact centreValuation_toWithTop_monotone bot_le

private theorem TauLemma.le_centreValuation_iff (C : Centre σ k)
    (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (hφ : ∀ i, φ (C.Y i) = MvPowerSeries.X i)
    (c : ℝ) (h : MvPowerSeries σ k) (hc : 0 ≤ c) :
    ((c : WithTop ℝ) ≤ centreValuation C h ↔
      ∀ b : σ →₀ ℕ, MvPowerSeries.coeff b (φ h) ≠ 0 → c ≤ exponentWeight C.w b) := by
  rw [centreValuation_apply, C.value_eq_iInf hφ h]
  have e : (c : WithTop ℝ) = centreValuation_toWithTop (ENNReal.ofReal c) := by
    rw [ENNReal.ofReal, centreValuation_toWithTop_coe, Real.coe_toNNReal _ hc]
  rw [e]
  have refl : ∀ x y : ENNReal, centreValuation_toWithTop x ≤ centreValuation_toWithTop y →
      x ≤ y := by
    intro x y hxy
    induction x using ENNReal.recTopCoe with
    | top =>
      induction y using ENNReal.recTopCoe with
      | top => exact le_rfl
      | coe y =>
        rw [centreValuation_toWithTop_top, centreValuation_toWithTop_coe] at hxy
        exact absurd hxy (by simp)
    | coe x =>
      induction y using ENNReal.recTopCoe with
      | top => exact le_top
      | coe y =>
        rw [centreValuation_toWithTop_coe, centreValuation_toWithTop_coe,
          WithTop.coe_le_coe] at hxy
        exact_mod_cast hxy
  constructor
  · intro H b hb
    have := (le_iInf₂_iff.mp (refl _ _ H)) b hb
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun s _ =>
      mul_nonneg (Nat.cast_nonneg _) (C.nonneg s))).mp this
  · intro H
    exact centreValuation_toWithTop_monotone (le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal (H b hb))

private theorem TauLemma.coeff_weightPart (om : σ → ℝ) (t a : ℝ)
    (P : Polynomial (MvPowerSeries σ k)) (i : ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β ((tauDerivation_weightPart om t a P).coeff i) =
      if exponentWeight om β + i * t = a then MvPowerSeries.coeff β (P.coeff i) else 0 := by
  classical
  unfold tauDerivation_weightPart
  rw [Polynomial.finsetSum_coeff, map_sum]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i (fun j _ hji => by
      erw [Polynomial.coeff_monomial_apply, if_neg hji, map_zero]) (fun h => absurd hi h)]
    erw [Polynomial.coeff_monomial_apply, if_pos rfl]
    rfl
  · rw [Finset.sum_eq_zero (fun j hj => by
      erw [Polynomial.coeff_monomial_apply, if_neg (show j ≠ i from fun h => hi (h ▸ hj)), map_zero])]
    rw [Polynomial.notMem_support_iff.mp hi, map_zero]
    split_ifs <;> rfl

theorem tauDerivation_nuHat_coeff_eq (C : Centre σ k) (hC : ∀ s, 0 < C.w s)
    (D : TauDerivation k σ C.w)
    (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (hφ : ∀ i, φ (C.Y i) = MvPowerSeries.X i)
    {F : Type*} [Field F] [Algebra (MvPowerSeries σ k) F] (nuHat : RealValuation F)
    (hnuHat : ∀ g, nuHat (algebraMap (MvPowerSeries σ k) F g) = centreValuation C g)
    (th' : F) (tstar : ℝ) (htstar : 0 < tstar)
    (Ga : Type*) [CommRing Ga] [IsDomain Ga] (ev : Polynomial (MvPolynomial σ k) →+* Ga)
    (hev_inj : Function.Injective (ev.comp Polynomial.C))
    (hev : ∀ (P : Polynomial (MvPowerSeries σ k)) (a : ℝ) (Q : Polynomial (MvPolynomial σ k)),
      (a : WithTop ℝ) ≤ rootGaussValue (centreValuation C) 0 tstar P →
        Q.map MvPolynomial.coeToMvPowerSeries.ringHom =
          tauDerivation_weightPart C.w tstar a (P.map φ.toRingHom) →
        (a : WithTop ℝ) ≤ nuHat (Polynomial.aeval th' P) ∧
          (nuHat (Polynomial.aeval th' P) = a ↔ ev Q ≠ 0))
    (W : Polynomial (MvPowerSeries σ k)) (aW : ℝ)
    (haW : rootGaussValue (centreValuation C) 0 tstar W = aW)
    (Ph Ps dPh : Polynomial (MvPolynomial σ k)) (kk : ℕ)
    (hin : (Ph ^ kk * Ps).map MvPolynomial.coeToMvPowerSeries.ringHom =
      tauDerivation_weightPart C.w tstar aW (W.map φ.toRingHom))
    (hdPh : ∀ i, ((dPh.coeff i : MvPolynomial σ k) : MvPowerSeries σ k) =
      PowerSeries.coeff 1 (D.tr (Ph.coeff i : MvPowerSeries σ k)))
    (hPh : ev Ph = 0) (hdPh0 : ev dPh ≠ 0) (hPs : ev Ps ≠ 0) :
    nuHat (∑ i ∈ W.support, algebraMap (MvPowerSeries σ k) F
        (PowerSeries.coeff kk (D.conj φ (W.coeff i))) * th' ^ i) =
      ((aW - kk * D.shift : ℝ) : WithTop ℝ) := by
  classical

  let π : ℝ → MvPowerSeries σ k → MvPowerSeries σ k := fun c g β =>
    if exponentWeight C.w β = c then MvPowerSeries.coeff β g else 0
  have hπ : ∀ c g β, MvPowerSeries.coeff β (π c g) =
      if exponentWeight C.w β = c then MvPowerSeries.coeff β g else 0 := fun _ _ _ => rfl
  have hcomm : ∀ (c : ℝ) (l : ℕ) (g : MvPowerSeries σ k),
      π (c - l * D.shift) (PowerSeries.coeff l (D.tr g)) = PowerSeries.coeff l (D.tr (π c g)) := by
    intro c l g
    refine MvPowerSeries.ext fun β => ?_
    rw [hπ]
    split_ifs with h
    · have hdiff := D.coeff_tr_eq_zero l (g - π c g) β fun β' hβ' => by
        rw [map_sub, hπ, if_pos (by linarith), sub_self]
      simpa only [map_sub, sub_eq_zero] using hdiff
    · symm
      exact D.coeff_tr_eq_zero l (π c g) β fun β' hβ' => by
        rw [hπ, if_neg (by intro h'; apply h; linarith)]

  have hfinw : ∀ c : ℝ, {β : σ →₀ ℕ | exponentWeight C.w β ≤ c}.Finite := by
    intro c
    let B : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => ⌈c / C.w s⌉₊
    refine (Set.finite_Iic B).subset fun b hb => ?_
    rw [Set.mem_Iic, Finsupp.le_def]
    intro s
    have h1 : (b s : ℝ) * C.w s ≤ exponentWeight C.w b :=
      Finset.single_le_sum (f := fun s => (b s : ℝ) * C.w s)
        (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hC s).le) (Finset.mem_univ s)
    have h2 : (b s : ℝ) ≤ c / C.w s := by
      rw [le_div_iff₀ (hC s)]
      exact h1.trans hb
    have h3 : b s ≤ ⌈c / C.w s⌉₊ := by exact_mod_cast h2.trans (Nat.le_ceil _)
    simpa [B] using h3

  have hsuppfin : ∀ (h : MvPolynomial σ k) (l : ℕ), (Function.support fun β =>
      MvPowerSeries.coeff β (PowerSeries.coeff l (D.tr (h : MvPowerSeries σ k)))).Finite := by
    intro h l
    refine ((h.support.finite_toSet).biUnion fun γ _ =>
      hfinw (exponentWeight C.w γ)).subset ?_
    intro β hβ
    by_contra hno
    apply hβ
    refine D.coeff_tr_eq_zero l _ β fun β' hβ' => ?_
    rw [MvPolynomial.coeff_coe]
    by_contra hne
    apply hno
    refine Set.mem_biUnion (MvPolynomial.mem_support_iff.mpr hne) ?_
    show exponentWeight C.w β ≤ exponentWeight C.w β'
    rw [hβ']
    nlinarith [D.shift_nonneg, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  let trf : MvPolynomial σ k → ℕ → MvPolynomial σ k := fun h l =>
    ∑ β ∈ (hsuppfin h l).toFinset, MvPolynomial.monomial β
      (MvPowerSeries.coeff β (PowerSeries.coeff l (D.tr (h : MvPowerSeries σ k))))
  have htrf : ∀ h l, ((trf h l : MvPolynomial σ k) : MvPowerSeries σ k) =
      PowerSeries.coeff l (D.tr (h : MvPowerSeries σ k)) := by
    intro h l
    refine MvPowerSeries.ext fun β => ?_
    rw [MvPolynomial.coeff_coe]
    simp only [trf, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hβ
    · rfl
    · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hβ
      exact hβ.symm
  let coeR : MvPolynomial σ k →+* MvPowerSeries σ k := MvPolynomial.coeToMvPowerSeries.ringHom
  have hcoeR : ∀ h, coeR h = (h : MvPowerSeries σ k) := fun _ => rfl
  have hmapinj : Function.Injective (PowerSeries.map coeR) := by
    intro f g hfg
    refine PowerSeries.ext fun l => MvPolynomial.coe_inj.mp ?_
    have := congrArg (PowerSeries.coeff l) hfg
    rwa [PowerSeries.coeff_map, PowerSeries.coeff_map, hcoeR, hcoeR] at this
  have hkey : ∀ h, PowerSeries.map coeR (PowerSeries.mk (trf h)) = D.tr (h : MvPowerSeries σ k) := by
    intro h
    refine PowerSeries.ext fun l => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hcoeR, htrf]
  let tr' : MvPolynomial σ k →+* PowerSeries (MvPolynomial σ k) :=
    { toFun := fun h => PowerSeries.mk (trf h)
      map_one' := hmapinj (by rw [hkey, MvPolynomial.coe_one, map_one, map_one])
      map_mul' := fun f g => hmapinj (by
        rw [map_mul, hkey, hkey, hkey, MvPolynomial.coe_mul, map_mul])
      map_zero' := hmapinj (by rw [hkey, MvPolynomial.coe_zero, map_zero, map_zero])
      map_add' := fun f g => hmapinj (by
        rw [map_add, hkey, hkey, hkey, MvPolynomial.coe_add, map_add]) }
  have htr' : ∀ h l, ((PowerSeries.coeff l (tr' h) : MvPolynomial σ k) : MvPowerSeries σ k) =
      PowerSeries.coeff l (D.tr (h : MvPowerSeries σ k)) := by
    intro h l
    show ((PowerSeries.coeff l (PowerSeries.mk (trf h)) : MvPolynomial σ k) :
      MvPowerSeries σ k) = _
    rw [PowerSeries.coeff_mk, htrf]
  have htr'0 : ∀ h, PowerSeries.coeff 0 (tr' h) = h := by
    intro h
    apply MvPolynomial.coe_inj.mp
    rw [htr', PowerSeries.coeff_zero_eq_constantCoeff_apply, D.constantCoeff_tr]

  let Ψ : Polynomial (PowerSeries (MvPolynomial σ k)) →+*
      PowerSeries (Polynomial (MvPolynomial σ k)) :=
    Polynomial.eval₂RingHom (PowerSeries.map Polynomial.C) (PowerSeries.C Polynomial.X)
  have hΨ : ∀ (M : Polynomial (PowerSeries (MvPolynomial σ k))) (l i : ℕ),
      (PowerSeries.coeff l (Ψ M)).coeff i = PowerSeries.coeff l (M.coeff i) := by
    intro M l i
    show (PowerSeries.coeff l (M.eval₂ (PowerSeries.map Polynomial.C)
      (PowerSeries.C Polynomial.X))).coeff i = _
    rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.finsetSum_coeff]
    simp only [← map_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
      Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  let TrP : Polynomial (MvPolynomial σ k) →+* PowerSeries (Polynomial (MvPolynomial σ k)) :=
    Ψ.comp (Polynomial.mapRingHom tr')
  have hTrP : ∀ (M : Polynomial (MvPolynomial σ k)) (l i : ℕ),
      (PowerSeries.coeff l (TrP M)).coeff i = PowerSeries.coeff l (tr' (M.coeff i)) := by
    intro M l i
    show (PowerSeries.coeff l (Ψ (M.map tr'))).coeff i = _
    rw [hΨ, Polynomial.coeff_map]
  have hTrP0 : ∀ M, PowerSeries.coeff 0 (TrP M) = M := fun M =>
    Polynomial.ext fun i => by rw [hTrP, htr'0]
  have hTrP1 : PowerSeries.coeff 1 (TrP Ph) = dPh := Polynomial.ext fun i => by
    rw [hTrP]
    apply MvPolynomial.coe_inj.mp
    rw [htr', hdPh]

  set M := Ph ^ kk * Ps with hMdef
  set Q := PowerSeries.coeff kk (TrP M) with hQdef
  have hevQ : ev Q ≠ 0 := by
    have e1 : ev Q = PowerSeries.coeff kk (PowerSeries.map ev (TrP M)) :=
      (PowerSeries.coeff_map _ _ _).symm
    rw [e1, hMdef, map_mul, map_pow, map_mul, map_pow]
    have hf0 : PowerSeries.constantCoeff (PowerSeries.map ev (TrP Ph)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hTrP0, hPh]
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hf0
    have hg0 : PowerSeries.constantCoeff g = ev dPh := by
      have := congrArg (PowerSeries.coeff 1) hg
      rw [PowerSeries.coeff_map, hTrP1] at this
      rw [this, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (PowerSeries.coeff_succ_X_mul 0 g).symm
    rw [hg, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hg0,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hTrP0]
    exact mul_ne_zero (pow_ne_zero _ hdPh0) hPs

  set P : Polynomial (MvPowerSeries σ k) := ∑ i ∈ W.support,
    Polynomial.monomial i (PowerSeries.coeff kk (D.conj φ (W.coeff i))) with hPdef
  have hPc : ∀ i, P.coeff i = PowerSeries.coeff kk (D.conj φ (W.coeff i)) := by
    intro i
    rw [hPdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Polynomial.notMem_support_iff.mp h, map_zero, map_zero]
  have hconj : ∀ g, φ (PowerSeries.coeff kk (D.conj φ g)) = PowerSeries.coeff kk (D.tr (φ g)) := by
    intro g
    show φ (PowerSeries.coeff kk (PowerSeries.map φ.symm.toRingHom (D.tr (φ g)))) = _
    rw [PowerSeries.coeff_map]
    exact φ.apply_symm_apply _
  have hinc : ∀ i, ((M.coeff i : MvPolynomial σ k) : MvPowerSeries σ k) =
      π (aW - i * tstar) (φ (W.coeff i)) := by
    intro i
    refine MvPowerSeries.ext fun β => ?_
    have := congrArg (fun R => MvPowerSeries.coeff β (Polynomial.coeff R i)) hin
    simp only [Polynomial.coeff_map, MvPolynomial.coeToMvPowerSeries.ringHom_apply] at this
    rw [this, TauLemma.coeff_weightPart, Polynomial.coeff_map, hπ]
    by_cases h : exponentWeight C.w β = aW - i * tstar
    · rw [if_pos (by linarith), if_pos h]
      rfl
    · rw [if_neg (fun h' => h (by linarith)), if_neg h]
  have hQ : Q.map MvPolynomial.coeToMvPowerSeries.ringHom =
      tauDerivation_weightPart C.w tstar (aW - kk * D.shift) (P.map φ.toRingHom) := by
    refine Polynomial.ext fun i => MvPowerSeries.ext fun β => ?_
    rw [Polynomial.coeff_map, MvPolynomial.coeToMvPowerSeries.ringHom_apply, hQdef, hTrP, htr',
      hinc, ← hcomm, hπ, TauLemma.coeff_weightPart, Polynomial.coeff_map]
    have e2 : φ.toRingHom (P.coeff i) = PowerSeries.coeff kk (D.tr (φ (W.coeff i))) := by
      rw [hPc]
      exact hconj _
    rw [e2]
    by_cases h : exponentWeight C.w β = aW - i * tstar - kk * D.shift
    · rw [if_pos h, if_pos (by linarith)]
    · rw [if_neg h, if_neg (fun h' => h (by linarith))]
  have hPa : ((aW - kk * D.shift : ℝ) : WithTop ℝ) ≤
      rootGaussValue (centreValuation C) 0 tstar P := by
    rw [le_rootGaussValue_iff]
    intro i
    have hWi := (le_rootGaussValue_iff _ 0 tstar W aW).mp (le_of_eq haW.symm) i
    simp only [map_zero, add_zero, Polynomial.comp_X] at hWi ⊢
    rw [hPc]
    have := TauDerivation.le_centreValuation_coeff C D φ hφ (W.coeff i) (aW - i * tstar) kk hWi
    convert this using 2
    ring
  have h := hev P (aW - kk * D.shift) Q hPa hQ
  have hval := h.2.mpr hevQ
  rw [← hval, hPdef, map_sum (Polynomial.aeval th')]
  refine congrArg nuHat (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.aeval_monomial]

theorem tauDerivation_exists_ev (C : Centre σ k) (hC : ∀ s, 0 < C.w s)
    (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (hφ : ∀ i, φ (C.Y i) = MvPowerSeries.X i)
    {F : Type uF} [Field F] [Algebra (MvPowerSeries σ k) F] (nuHat : RealValuation F)
    (hnuHat : ∀ g, nuHat (algebraMap (MvPowerSeries σ k) F g) = centreValuation C g)
    (th' : F) (hint : IsIntegral (MvPowerSeries σ k) th')
    (tstar : ℝ) (htstar : 0 < tstar) (hth' : nuHat th' = tstar) :
    ∃ (Ga : Type uF) (_ : CommRing Ga) (_ : IsDomain Ga)
      (ev : Polynomial (MvPolynomial σ k) →+* Ga),
      Function.Injective (ev.comp Polynomial.C) ∧
      ∀ (P : Polynomial (MvPowerSeries σ k)) (a : ℝ) (Q : Polynomial (MvPolynomial σ k)),
        (a : WithTop ℝ) ≤ rootGaussValue (centreValuation C) 0 tstar P →
          Q.map MvPolynomial.coeToMvPowerSeries.ringHom =
            tauDerivation_weightPart C.w tstar a (P.map φ.toRingHom) →
          (a : WithTop ℝ) ≤ nuHat (Polynomial.aeval th' P) ∧
            (nuHat (Polynomial.aeval th' P) = a ↔ ev Q ≠ 0) := by
  classical
  let E := AlgebraicClosure F
  obtain ⟨w, hw⟩ := RealValuation.exists_extension (L := F) (E := E) nuHat
  obtain ⟨ac, hac⟩ := RealValuation.exists_isAngularComponent w
  let ι : MvPowerSeries σ k →+* E :=
    (algebraMap F E).comp (algebraMap (MvPowerSeries σ k) F)
  let φ' : MvPowerSeries σ k →+* E := ι.comp φ.symm.toRingHom
  have hνι : ∀ g, w (ι g) = centreValuation C g := fun g => by
    simp only [ι, RingHom.comp_apply, hw, hnuHat]
  have hφ'ι : ∀ g, φ' (φ g) = ι g := fun g => by
    show ι (φ.symm (φ g)) = ι g
    rw [AlgEquiv.symm_apply_apply]
  have hφ' : ∀ (g : MvPowerSeries σ k) (a : ℝ), ((a : WithTop ℝ) ≤ w (φ' g) ↔
      g ∈ (Centre.standard C.w fun s => (hC s).le).ideal a) := by
    intro g a
    have e1 : w (φ' g) = centreValuation C (φ.symm g) := hνι _
    rw [e1, show (g ∈ (Centre.standard (k := k) C.w fun s => (hC s).le).ideal a ↔
        ∀ b, MvPowerSeries.coeff b g ≠ 0 → a ≤ exponentWeight C.w b) from
      (Centre.standard (k := k) C.w fun s => (hC s).le).mem_ideal_iff
        (φ := AlgEquiv.refl) (fun _ => rfl) a g]
    by_cases ha : 0 ≤ a
    · rw [TauLemma.le_centreValuation_iff C φ hφ a _ ha, φ.apply_symm_apply]
    · push Not at ha
      constructor
      · intro _ b _
        exact ha.le.trans (Finset.sum_nonneg fun s _ =>
          mul_nonneg (Nat.cast_nonneg _) (hC s).le)
      · intro _
        exact (WithTop.coe_le_coe.mpr ha.le).trans (TauLemma.centreValuation_nonneg C _)
  have hint' : ∀ c : k, (φ'.comp MvPowerSeries.C) c ∈ w.integers := fun c => by
    rw [RealValuation.mem_integers_iff, RingHom.comp_apply]
    have e1 : w (φ' (MvPowerSeries.C c)) = centreValuation C (φ.symm (MvPowerSeries.C c)) :=
      hνι _
    rw [e1]
    exact TauLemma.centreValuation_nonneg C _
  let ρ0 : k →+* w.integers := (φ'.comp MvPowerSeries.C).codRestrict w.integers hint'
  let ρ : k →+* w.residueField := (IsLocalRing.residue w.integers).comp ρ0
  have hρ : ∀ (c : k) (x : w.integers), (x : E) = φ' (MvPowerSeries.C c) →
      ρ c = IsLocalRing.residue w.integers x := by
    intro c x hx
    simp only [ρ, RingHom.comp_apply]
    congr 1
    exact Subtype.ext hx.symm
  let ev0 : MvPolynomial σ k →+* AddMonoidAlgebra w.residueField ℝ :=
    MvPolynomial.eval₂Hom ((algebraMap w.residueField (AddMonoidAlgebra w.residueField ℝ)).comp ρ)
      (fun s => initialForm w ac (φ' (MvPowerSeries.X s)))
  let θ : E := algebraMap F E th'
  let ev : Polynomial (MvPolynomial σ k) →+* AddMonoidAlgebra w.residueField ℝ :=
    Polynomial.eval₂RingHom ev0 (initialForm w ac θ)
  have hθ : w θ = ((tstar : ℝ) : WithTop ℝ) := by rw [hw, hth']
  have hsub : ∀ (x : WithTop ℝ) (a c : ℝ),
      ((a - c : ℝ) : WithTop ℝ) ≤ x ↔ (a : WithTop ℝ) ≤ x + (c : WithTop ℝ) := by
    intro x a c
    induction x using WithTop.recTopCoe with
    | top => simp
    | coe x =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
      constructor <;> intro h <;> linarith
  refine ⟨AddMonoidAlgebra w.residueField ℝ, inferInstance, NoZeroDivisors.to_isDomain _, ev,
    ?_, ?_⟩
  · have : ev.comp Polynomial.C = ev0 := by
      refine RingHom.ext fun x => ?_
      show Polynomial.eval₂ ev0 _ (Polynomial.C x) = ev0 x
      rw [Polynomial.eval₂_C]
    rw [this]
    exact eval₂_initialForm_injective w ac hac hC φ' hφ' ρ hρ
  · intro P a Q hPa hQ
    have hcoef : ∀ i : ℕ, ((a - i * tstar : ℝ) : WithTop ℝ) ≤ centreValuation C (P.coeff i) := by
      intro i
      have := (le_rootGaussValue_iff _ 0 tstar P a).mp hPa i
      simpa using this
    set W : Polynomial E := P.map ι with hWdef
    have hWc : ∀ i, W.coeff i = ι (P.coeff i) := fun i => Polynomial.coeff_map _ _
    have hWi : ∀ i : ℕ, ((a - i * tstar : ℝ) : WithTop ℝ) ≤ w (W.coeff i) := fun i => by
      rw [hWc, hνι]
      exact hcoef i
    have hgauss : ((a : ℝ) : WithTop ℝ) ≤ gaussValue w tstar W := by
      unfold gaussValue
      exact Finset.le_inf fun i _ => (hsub _ _ _).mp (hWi i)
    have hevalE : algebraMap F E (Polynomial.aeval th' P) = W.eval θ := by
      rw [hWdef, Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have hν : nuHat (Polynomial.aeval th' P) = w (W.eval θ) := by rw [← hevalE, hw]
    have hge : ((a : ℝ) : WithTop ℝ) ≤ w (W.eval θ) := by
      rw [Polynomial.eval_eq_sum_range]
      refine AddValuation.map_le_sum w fun i _ => ?_
      rw [AddValuation.map_mul, AddValuation.map_pow, hθ, ← WithTop.coe_nsmul, nsmul_eq_mul,
        ← hsub]
      exact hWi i
    have hin := initialFormAt_eval w ac hac hθ W hgauss
    have hQi : ∀ i : ℕ, initialFormAt w ac (a - i * tstar) (W.coeff i) = ev0 (Q.coeff i) := by
      intro i
      rw [hWc, ← hφ'ι]
      refine initialFormAt_eq_eval₂_weightPart w ac hac hC φ' hφ' ρ hρ ?_ (Q.coeff i) ?_
      · rw [hφ'ι, hνι]
        exact hcoef i
      · intro b
        have := congrArg (fun R => MvPowerSeries.coeff b (Polynomial.coeff R i)) hQ
        simp only [Polynomial.coeff_map, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coeff_coe] at this
        rw [this, TauLemma.coeff_weightPart, Polynomial.coeff_map]
        by_cases h : exponentWeight C.w b = a - i * tstar
        · rw [if_pos (by linarith), if_pos h]
          rfl
        · rw [if_neg (fun h' => h (by linarith)), if_neg h]
    have hR : (∑ i ∈ Finset.range (W.natDegree + 1),
        Polynomial.monomial i (initialFormAt w ac (a - (i : ℝ) * tstar) (W.coeff i))) =
        Q.map ev0 := by
      refine Polynomial.ext fun i => ?_
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_map, ← hQi]
      simp only [Polynomial.coeff_monomial_apply]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [Finset.mem_range, not_lt] at h
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        unfold initialFormAt
        rw [AddValuation.map_zero, if_neg WithTop.top_ne_coe]
    rw [hR] at hin
    have hevQ : ev Q = initialFormAt w ac a (W.eval θ) := by
      rw [hin]
      exact Polynomial.eval₂_eq_eval_map ev0
    refine ⟨hν ▸ hge, ?_⟩
    rw [hν, hevQ]
    constructor
    · intro h
      rw [initialFormAt, if_pos h]
      refine initialForm_ne_zero w ac ?_
      intro h0
      rw [h0, AddValuation.map_zero] at h
      exact WithTop.top_ne_coe h
    · intro h
      by_contra h'
      exact h (by rw [initialFormAt, if_neg h'])

end LargeCharacteristic
