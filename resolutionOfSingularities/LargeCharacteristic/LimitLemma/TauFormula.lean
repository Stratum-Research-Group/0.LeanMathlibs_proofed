import LargeCharacteristic.LimitLemma.FineHasse
import LargeCharacteristic.LimitLemma.RootData
import LargeCharacteristic.LimitLemma.TauLemma

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

section Determinacy

variable {k σ : Type*} [Field k] [Fintype σ]

theorem TauFormula.exponentWeight_single (om : σ → ℝ) (s : σ) (n : ℕ) :
    exponentWeight om (Finsupp.single s n) = n * om s := by
  classical
  simp [exponentWeight, Finsupp.single_apply]

def TauFormula.weightFinset (om : σ → ℝ) (a : ℝ) : Finset (σ →₀ ℕ) := by
  classical
  exact (Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun s => ⌈a / om s⌉₊)).filter
    fun β => exponentWeight om β = a

theorem TauFormula.mem_weightFinset (om : σ → ℝ) (hom : ∀ s, 0 < om s) (a : ℝ)
    (β : σ →₀ ℕ) : β ∈ TauFormula.weightFinset om a ↔ exponentWeight om β = a := by
  classical
  unfold TauFormula.weightFinset
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨⟨zero_le, fun s => ?_⟩, h⟩⟩
  show β s ≤ ⌈a / om s⌉₊
  have h1 : (β s : ℝ) * om s ≤ a := by
    rw [← h]
    unfold exponentWeight
    exact Finset.single_le_sum (f := fun t => (β t : ℝ) * om t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hom t).le) (Finset.mem_univ s)
  have h2 : (β s : ℝ) ≤ a / om s := by rw [le_div_iff₀ (hom s)]; exact h1
  exact_mod_cast h2.trans (Nat.le_ceil _)

def TauFormula.trunc (N : Finset (σ →₀ ℕ)) (g : MvPowerSeries σ k) : MvPolynomial σ k :=
  ∑ β ∈ N, MvPolynomial.monomial β (coeff β g)

theorem TauFormula.coeff_trunc (N : Finset (σ →₀ ℕ)) (g : MvPowerSeries σ k) (β : σ →₀ ℕ) :
    coeff β (TauFormula.trunc N g : MvPowerSeries σ k) = if β ∈ N then coeff β g else 0 := by
  classical
  rw [MvPolynomial.coeff_coe, TauFormula.trunc, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : β ∈ N <;> simp [h]

theorem TauFormula.eq_on_polynomial {T : Type*} [Semiring T]
    (F G : MvPowerSeries σ k →+* T) (hC : ∀ c, F (C c) = G (C c))
    (hX : ∀ j, F (X j) = G (X j)) (P : MvPolynomial σ k) :
    F (P : MvPowerSeries σ k) = G (P : MvPowerSeries σ k) := by
  have h : F.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      G.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_C]
      exact hC c
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X]
      exact hX j
  exact congrArg (fun f => f P) h

theorem TauFormula.coeff_tr_trunc {om : σ → ℝ} (hom : ∀ s, 0 < om s) (D : TauDerivation k σ om)
    (g : MvPowerSeries σ k) (l : ℕ) (β : σ →₀ ℕ) :
    coeff β (PowerSeries.coeff l (D.tr g)) = coeff β (PowerSeries.coeff l (D.tr
      (TauFormula.trunc (TauFormula.weightFinset om (exponentWeight om β + l * D.shift)) g :
        MvPowerSeries σ k))) := by
  classical
  set N := TauFormula.weightFinset om (exponentWeight om β + l * D.shift)
  have h := D.coeff_tr_eq_zero l (g - (TauFormula.trunc N g : MvPowerSeries σ k)) β
    (fun β' hβ' => by
      rw [map_sub, TauFormula.coeff_trunc, if_pos ((TauFormula.mem_weightFinset om hom _ β').mpr hβ'),
        sub_self])
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at h
  exact h

end Determinacy

section Shift

variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

def TauFormula.shiftHom (i : σ) : MvPowerSeries σ k →+* PowerSeries (MvPowerSeries σ k) where
  toFun g := PowerSeries.mk fun l => hasseDerivRing (Finsupp.single i l) g
  map_one' := by
    refine PowerSeries.ext fun l => ?_
    rw [PowerSeries.coeff_mk, ← map_one (C : k →+* MvPowerSeries σ k), HasseRing.hasseDerivRing_C,
      PowerSeries.coeff_one, map_one]
    by_cases hl : l = 0 <;> simp [hl]
  map_mul' f g := by
    refine PowerSeries.ext fun l => ?_
    rw [PowerSeries.coeff_mk, HasseRing.hasseDerivRing_mul, PowerSeries.coeff_mul,
      Finsupp.antidiagonal_single, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [PowerSeries.coeff_mk]
  map_zero' := by
    refine PowerSeries.ext fun l => ?_
    rw [PowerSeries.coeff_mk, HasseRing.hasseDerivRing_zero_right, map_zero]
  map_add' f g := by
    refine PowerSeries.ext fun l => ?_
    rw [PowerSeries.coeff_mk, HasseRing.hasseDerivRing_add, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]

theorem TauFormula.coeff_shiftHom (i : σ) (g : MvPowerSeries σ k) (l : ℕ) :
    PowerSeries.coeff l (TauFormula.shiftHom i g) = hasseDerivRing (Finsupp.single i l) g := by
  show PowerSeries.coeff l (PowerSeries.mk fun l => hasseDerivRing (Finsupp.single i l) g) = _
  exact PowerSeries.coeff_mk _ _

end Shift

theorem tauFormula_shift {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ] {om : σ → ℝ}
    (hom : ∀ s, 0 < om s) (D : TauDerivation k σ om) (i : σ) (hsh : D.shift = om i)
    (hC : ∀ c : k, D.tr (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c))
    (hXo : ∀ j, j ≠ i → D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j))
    (hXi : D.tr (MvPowerSeries.X i) = PowerSeries.C (MvPowerSeries.X i) + PowerSeries.X)
    (g : MvPowerSeries σ k) (l : ℕ) :
    PowerSeries.coeff l (D.tr g) = hasseDerivRing (Finsupp.single i l) g := by
  classical
  have hCeq : ∀ c, D.tr (C c) = TauFormula.shiftHom i (C c) := by
    intro c
    rw [hC]
    refine PowerSeries.ext fun n => ?_
    rw [TauFormula.coeff_shiftHom, HasseRing.hasseDerivRing_C, PowerSeries.coeff_C]
    by_cases hn : n = 0 <;> simp [hn]
  have hXeq : ∀ j, D.tr (X j) = TauFormula.shiftHom i (X j) := by
    intro j
    refine PowerSeries.ext fun n => ?_
    rw [TauFormula.coeff_shiftHom, HasseRing.hasseDerivRing_X]
    by_cases hj : j = i
    · subst hj
      rw [hXi, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
      rcases n with _ | _ | n <;> simp
    · rw [hXo j hj, PowerSeries.coeff_C]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn, Finsupp.single_eq_single_iff, Ne.symm hj]
  ext β
  rw [TauFormula.coeff_tr_trunc hom D g l β,
    TauFormula.eq_on_polynomial D.tr (TauFormula.shiftHom i) hCeq hXeq,
    TauFormula.coeff_shiftHom, HasseRing.coeff_hasseDerivRing, HasseRing.coeff_hasseDerivRing,
    TauFormula.coeff_trunc, if_pos]
  rw [TauFormula.mem_weightFinset om hom, exponentWeight_add, TauFormula.exponentWeight_single, hsh]

section Taylor

variable {k σ : Type*} [Field k] [Fintype σ] {ι : Type*}

def TauFormula.taylorCoeff (b : ι → k) (i₀ : ι) (l : ℕ) (g : MvPowerSeries σ k) :
    MvPowerSeries σ k :=
  fun β => MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
    (taylorMap b {i₀} (MvPowerSeries.coeff β g))

theorem TauFormula.coeff_taylorCoeff (b : ι → k) (i₀ : ι) (l : ℕ) (g : MvPowerSeries σ k)
    (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (TauFormula.taylorCoeff b i₀ l g) =
      MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
        (taylorMap b {i₀} (MvPowerSeries.coeff β g)) :=
  rfl

def TauFormula.taylorHom (b : ι → k) (i₀ : ι) :
    MvPowerSeries σ k →+* PowerSeries (MvPowerSeries σ k) := by
  classical
  let e₀ : ({i₀} : Set ι) := ⟨i₀, Set.mem_singleton i₀⟩
  let T := taylorMap b {i₀}
  let Dl : ℕ → k → k := fun l c => MvPowerSeries.coeff (Finsupp.single e₀ l) (T c)
  have hDadd : ∀ l x y, Dl l (x + y) = Dl l x + Dl l y := fun l x y => by
    simp only [Dl, map_add]
  have hDzero : ∀ l, Dl l 0 = 0 := fun l => by simp only [Dl, map_zero]
  have hDsum : ∀ l (s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) (f : (σ →₀ ℕ) × (σ →₀ ℕ) → k),
      Dl l (∑ x ∈ s, f x) = ∑ x ∈ s, Dl l (f x) := fun l s f => by
    show MvPowerSeries.coeff _ (T (∑ x ∈ s, f x)) = ∑ x ∈ s, MvPowerSeries.coeff _ (T (f x))
    rw [map_sum, map_sum]
  have hDmul : ∀ l x y, Dl l (x * y) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal l, Dl q.1 x * Dl q.2 y := fun l x y => by
    simp only [Dl, map_mul]
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    rfl
  have hDone : ∀ l, Dl l 1 = if l = 0 then 1 else 0 := fun l => by
    simp only [Dl, map_one, MvPowerSeries.coeff_one]
    by_cases hl : l = 0
    · simp [hl]
    · rw [if_neg, if_neg hl]
      intro h
      exact hl (by simpa using congrArg (fun f => f e₀) h)
  let dl : ℕ → MvPowerSeries σ k → MvPowerSeries σ k := TauFormula.taylorCoeff b i₀
  have hdl : ∀ l g β, MvPowerSeries.coeff β (dl l g) = Dl l (MvPowerSeries.coeff β g) :=
    fun l g β => TauFormula.coeff_taylorCoeff b i₀ l g β
  exact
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

theorem TauFormula.coeff_taylorHom (b : ι → k) (i₀ : ι) (g : MvPowerSeries σ k) (l : ℕ)
    (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (PowerSeries.coeff l (TauFormula.taylorHom b i₀ g)) =
      MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
        (taylorMap b {i₀} (MvPowerSeries.coeff e g)) := by
  simp only [TauFormula.taylorHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [PowerSeries.coeff_mk, TauFormula.coeff_taylorCoeff]

end Taylor

theorem tauFormula_taylor {k σ : Type*} [Field k] [Fintype σ] {om : σ → ℝ} (hom : ∀ s, 0 < om s)
    {ι : Type*} (b : ι → k) (i₀ : ι) (D : TauDerivation k σ om) (hsh : D.shift = 0)
    (hC : ∀ c : k, D.tr (MvPowerSeries.C c) = PowerSeries.mk fun l =>
      MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
        (taylorMap b {i₀} c)))
    (hX : ∀ j, D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j))
    (g : MvPowerSeries σ k) (l : ℕ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (PowerSeries.coeff l (D.tr g)) =
      MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
        (taylorMap b {i₀} (MvPowerSeries.coeff e g)) := by
  classical
  have hCeq : ∀ c, D.tr (C c) = TauFormula.taylorHom b i₀ (C c) := by
    intro c
    rw [hC]
    refine PowerSeries.ext fun n => MvPowerSeries.ext fun β => ?_
    rw [TauFormula.coeff_taylorHom, PowerSeries.coeff_mk, MvPowerSeries.coeff_C,
      MvPowerSeries.coeff_C]
    split_ifs
    · rfl
    · rw [map_zero, map_zero]
  have hXeq : ∀ j, D.tr (X j) = TauFormula.taylorHom b i₀ (X j) := by
    intro j
    rw [hX]
    refine PowerSeries.ext fun n => MvPowerSeries.ext fun β => ?_
    rw [TauFormula.coeff_taylorHom, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
    by_cases h1 : β = Finsupp.single j 1 <;> by_cases h2 : n = 0
    · simp [h1, h2, MvPowerSeries.coeff_X]
    · simp only [h1, h2, if_true, if_false, map_zero, map_one, MvPowerSeries.coeff_one]
      rw [if_neg]
      intro h
      exact h2 (by simpa using congrArg (fun f => f ⟨i₀, Set.mem_singleton i₀⟩) h)
    · simp [h1, h2, MvPowerSeries.coeff_X]
    · simp [h1, h2]
  rw [TauFormula.coeff_tr_trunc hom D g l e,
    TauFormula.eq_on_polynomial D.tr (TauFormula.taylorHom b i₀) hCeq hXeq,
    TauFormula.coeff_taylorHom, TauFormula.coeff_trunc, if_pos]
  rw [TauFormula.mem_weightFinset om hom, hsh, mul_zero, add_zero]

section Ord

variable {k : Type*} [Field k] {m : ℕ}

theorem TauFormula.exponentWeight_one (b : Fin m →₀ ℕ) :
    exponentWeight (fun _ => (1 : ℝ)) b = (b.degree : ℝ) := by
  simp [exponentWeight, Finsupp.degree_eq_sum]

theorem TauFormula.ord_nonneg (g : MvPowerSeries (Fin m) k) :
    (0 : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) g := by
  rw [centreValuation_apply, ← centreValuation_toWithTop_zero]
  exact centreValuation_toWithTop_monotone bot_le

theorem TauFormula.le_ord_iff (c : ℝ) (hc : 0 ≤ c) (g : MvPowerSeries (Fin m) k) :
    (c : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) g ↔
      ∀ b : Fin m →₀ ℕ, coeff b g ≠ 0 → c ≤ (b.degree : ℝ) := by
  set C := rootOrdCentre k m
  have hφ : ∀ s, (AlgEquiv.refl : MvPowerSeries (Fin m) k ≃ₐ[k] _) (C.Y s) = X s := fun s => rfl
  rw [centreValuation_apply, C.value_eq_iInf hφ g]
  have e : (c : WithTop ℝ) = centreValuation_toWithTop (ENNReal.ofReal c) := by
    rw [ENNReal.ofReal, centreValuation_toWithTop_coe, Real.coe_toNNReal _ hc]
  rw [e]
  have hw : C.w = fun _ => (1 : ℝ) := rfl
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
    rw [hw, TauFormula.exponentWeight_one] at this
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp this
  · intro H
    refine centreValuation_toWithTop_monotone (le_iInf₂ fun b hb => ?_)
    rw [hw, TauFormula.exponentWeight_one]
    exact ENNReal.ofReal_le_ofReal (H b hb)

theorem TauFormula.ord_le_of_forall {g h : MvPowerSeries (Fin m) k}
    (H : ∀ c : ℝ, 0 ≤ c → (c : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) g →
      (c : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) h) :
    centreValuation (rootOrdCentre k m) g ≤ centreValuation (rootOrdCentre k m) h := by
  have H' : ∀ c : ℝ, (c : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) g →
      (c : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) h := by
    intro c hc
    by_cases hc0 : 0 ≤ c
    · exact H c hc0 hc
    · exact le_trans (WithTop.coe_le_coe.mpr (le_of_lt (not_le.mp hc0)))
        (TauFormula.ord_nonneg h)
  induction hx : centreValuation (rootOrdCentre k m) g using WithTop.recTopCoe with
  | top =>
    rw [hx] at H'
    induction hy : centreValuation (rootOrdCentre k m) h using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe r =>
      have := H' (r + 1) le_top
      rw [hy, WithTop.coe_le_coe] at this
      linarith
  | coe r =>
    rw [hx] at H'
    exact H' r le_rfl

theorem tauFormula_ord_coeffMap {k : Type*} [Field k] {m : ℕ} (d : k →+ k)
    (g : MvPowerSeries (Fin m) k) :
    centreValuation (rootOrdCentre k m) g ≤
      centreValuation (rootOrdCentre k m) (fun e => d (MvPowerSeries.coeff e g) :
        MvPowerSeries (Fin m) k) := by
  set g' : MvPowerSeries (Fin m) k := fun e => d (MvPowerSeries.coeff e g) with hg'
  refine TauFormula.ord_le_of_forall fun c hc hg => ?_
  rw [TauFormula.le_ord_iff c hc] at hg ⊢
  intro b hb
  apply hg b
  intro h0
  apply hb
  rw [MvPowerSeries.coeff_apply]
  show d (MvPowerSeries.coeff b g) = 0
  rw [h0, map_zero]

theorem tauFormula_ord_hasse {k : Type*} [Field k] {m : ℕ} (i : Fin m) (l : ℕ)
    (g : MvPowerSeries (Fin m) k) (a : ℝ)
    (ha : (a : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) g) :
    ((a - l : ℝ) : WithTop ℝ) ≤
      centreValuation (rootOrdCentre k m) (hasseDerivRing (Finsupp.single i l) g) := by
  by_cases hal : a - l ≤ 0
  · exact le_trans (WithTop.coe_le_coe.mpr hal) (TauFormula.ord_nonneg _)
  push Not at hal
  have ha0 : 0 ≤ a := by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith
  rw [TauFormula.le_ord_iff a ha0] at ha
  rw [TauFormula.le_ord_iff _ hal.le]
  intro b hb
  rw [HasseRing.coeff_hasseDerivRing] at hb
  have hne : coeff (b + Finsupp.single i l) g ≠ 0 := by
    intro h0
    apply hb
    rw [h0, mul_zero]
  have h1 := ha _ hne
  have hdeg : (b + Finsupp.single i l).degree = b.degree + l := by
    simp [Finsupp.degree_eq_sum, Finset.sum_add_distrib, Finsupp.single_apply]
  rw [hdeg] at h1
  push_cast at h1
  linarith

theorem tauFormula_ord_one_le {k : Type*} [Field k] {m : ℕ} (g : MvPowerSeries (Fin m) k)
    (hg : MvPowerSeries.constantCoeff g = 0) :
    (1 : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) g := by
  have := (TauFormula.le_ord_iff (k := k) (m := m) 1 zero_le_one g).mpr
  refine this fun b hb => ?_
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg])
  have : 1 ≤ b.degree := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    exact hb0 ((Finsupp.degree_eq_zero_iff b).mp h)
  exact_mod_cast this

theorem TauFormula.natCast_le_ord_iff (N : ℕ) (g : MvPowerSeries (Fin m) k) :
    ((N : ℝ) : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) g ↔
      g ∈ seriesMaximalIdeal (Fin m) k ^ N := by
  rw [TauFormula.le_ord_iff _ (Nat.cast_nonneg N), ← le_seriesOrder_iff_mem_pow]
  constructor
  · intro H
    apply MvPowerSeries.le_order
    intro d hd
    by_contra hne
    have := H d hne
    have hd' : d.degree < N := by exact_mod_cast hd
    have : (N : ℝ) ≤ d.degree := this
    have : N ≤ d.degree := by exact_mod_cast this
    omega
  · intro H b hb
    have := MvPowerSeries.order_le hb
    have h2 : (N : ℕ∞) ≤ b.degree := le_trans H this
    exact_mod_cast h2

theorem TauFormula.ord_le_ord_algEquiv (φ : MvPowerSeries (Fin m) k ≃ₐ[k] MvPowerSeries (Fin m) k)
    (g : MvPowerSeries (Fin m) k) :
    centreValuation (rootOrdCentre k m) g ≤ centreValuation (rootOrdCentre k m) (φ g) := by
  refine TauFormula.ord_le_of_forall fun c hc hg => ?_
  have hN : ((⌈c⌉₊ : ℝ) : WithTop ℝ) ≤ centreValuation (rootOrdCentre k m) g := by
    rw [TauFormula.le_ord_iff _ (Nat.cast_nonneg _)]
    rw [TauFormula.le_ord_iff c hc] at hg
    intro b hb
    have := hg b hb
    exact_mod_cast Nat.ceil_le.mpr this
  rw [TauFormula.natCast_le_ord_iff] at hN
  have h2 := FormalInverseFunction.algEquiv_mem_pow φ hN
  rw [← TauFormula.natCast_le_ord_iff] at h2
  exact le_trans (WithTop.coe_le_coe.mpr (Nat.le_ceil c)) h2

theorem tauFormula_ord_algEquiv {k : Type*} [Field k] {m : ℕ}
    (φ : MvPowerSeries (Fin m) k ≃ₐ[k] MvPowerSeries (Fin m) k) (g : MvPowerSeries (Fin m) k) :
    centreValuation (rootOrdCentre k m) (φ g) = centreValuation (rootOrdCentre k m) g := by
  apply le_antisymm
  · have := TauFormula.ord_le_ord_algEquiv φ.symm (φ g)
    rwa [AlgEquiv.symm_apply_apply] at this
  · exact TauFormula.ord_le_ord_algEquiv φ g

end Ord

theorem TauFormula.coeff_conj {k σ : Type*} [Field k] [Fintype σ] {om : σ → ℝ}
    (D : TauDerivation k σ om) (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k)
    (h : MvPowerSeries σ k) (s : ℕ) :
    PowerSeries.coeff s (D.conj φ h) = φ.symm (PowerSeries.coeff s (D.tr (φ h))) := by
  simp only [TauDerivation.conj, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map]
  rfl

theorem TauFormula.red_pBasisDeriv {p m : ℕ} (S : Setting.{u} p m) {ι : Type*} (b : ι → S.k)
    (i₀ : ι) (s : ℕ) (h : S.Lam) :
    S.red (S.pBasisDeriv b i₀ s h) = TauFormula.taylorCoeff b i₀ s (S.red h) := by
  ext e
  rw [TauFormula.coeff_taylorCoeff]
  simp only [Setting.red, MvPowerSeries.coeff_map]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1 : coeff e (S.pBasisDeriv b i₀ s h) = PowerSeries.mk fun m =>
      coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ s)
        (taylorMap b {i₀} (PowerSeries.coeff m (coeff e h))) := rfl
  rw [h1, PowerSeries.coeff_mk]

theorem tauFormula_red_shift {p m : ℕ} (S : Setting.{u} p m) {om : Fin m → ℝ} (hom : ∀ s, 0 < om s)
    (D : TauDerivation S.k (Fin m) om) (i : Fin m) (hsh : D.shift = om i)
    (hC : ∀ c : S.k, D.tr (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c))
    (hXo : ∀ j, j ≠ i → D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j))
    (hXi : D.tr (MvPowerSeries.X i) = PowerSeries.C (MvPowerSeries.X i) + PowerSeries.X)
    {Xc : Fin m → S.Lam} (φΛ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφΛ : ∀ l, φΛ (X l) = Xc l)
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ l, φ (S.red (Xc l)) = X l) (g : S.Lam) (s : ℕ) :
    S.red (φΛ (hasseDerivRing (Finsupp.single i s) (φΛ.symm g))) =
      PowerSeries.coeff s (D.conj φ (S.red g)) := by
  classical
  have hψ : ∀ l, φ.symm (X l) = S.red (Xc l) := fun l => by
    rw [← hφ l, AlgEquiv.symm_apply_apply]
  rw [UbarHasse.red_hasseDeriv S φΛ hφΛ φ.symm hψ, AlgEquiv.symm_symm, TauFormula.coeff_conj,
    tauFormula_shift hom D i hsh hC hXo hXi, HasseRing.hasseDerivRing_eq_hasseDeriv]

theorem tauFormula_red_taylor {p m : ℕ} (S : Setting.{u} p m) {om : Fin m → ℝ}
    (hom : ∀ s, 0 < om s) {ι : Type*} (b : ι → S.k) (i₀ : ι) (D : TauDerivation S.k (Fin m) om)
    (hsh : D.shift = 0)
    (hC : ∀ c : S.k, D.tr (MvPowerSeries.C c) = PowerSeries.mk fun l =>
      MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
        (taylorMap b {i₀} c)))
    (hX : ∀ j, D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j))
    {Xc : Fin m → S.Lam} (φΛ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφΛ : ∀ l, φΛ (X l) = Xc l)
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ l, φ (S.red (Xc l)) = X l) (g : S.Lam) (s : ℕ) :
    S.red (φΛ (S.pBasisDeriv b i₀ s (φΛ.symm g))) = PowerSeries.coeff s (D.conj φ (S.red g)) := by
  classical
  have hψ : ∀ l, φ.symm (X l) = S.red (Xc l) := fun l => by
    rw [← hφ l, AlgEquiv.symm_apply_apply]
  have h1 : S.red (φΛ.symm g) = φ (S.red g) := by
    have h2 := UbarHasse.red_algEquiv S φΛ hφΛ φ.symm hψ (φΛ.symm g)
    rw [φΛ.apply_symm_apply] at h2
    rw [h2, AlgEquiv.apply_symm_apply]
  rw [UbarHasse.red_algEquiv S φΛ hφΛ φ.symm hψ, TauFormula.red_pBasisDeriv, h1,
    TauFormula.coeff_conj]
  congr 1
  ext e
  rw [tauFormula_taylor hom b i₀ D hsh hC hX, TauFormula.coeff_taylorCoeff]

end LimitLemma

end LargeCharacteristic

end
