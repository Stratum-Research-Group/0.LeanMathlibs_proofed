import Mathlib
import LargeCharacteristic.RealValuation

noncomputable section

namespace LargeCharacteristic

open Polynomial

def rootGaussValue {S : Type*} [CommRing S] (v : RealValuation S) (c : S) (R : ℝ) (g : S[X]) :
    WithTop ℝ :=
  (g.comp (X + C c)).support.inf fun i =>
    v ((g.comp (X + C c)).coeff i) + (((i : ℝ) * R : ℝ) : WithTop ℝ)

theorem le_rootGaussValue_iff {S : Type*} [CommRing S] (v : RealValuation S) (c : S) (R : ℝ)
    (g : S[X]) (a : ℝ) :
    (a : WithTop ℝ) ≤ rootGaussValue v c R g ↔
      ∀ i : ℕ, ((a - (i : ℝ) * R : ℝ) : WithTop ℝ) ≤ v ((g.comp (X + C c)).coeff i) := by
  classical
  unfold rootGaussValue
  rw [Finset.le_inf_iff]
  constructor
  · intro H i
    by_cases hi : i ∈ (g.comp (X + C c)).support
    · have h1 := H i hi
      generalize v ((g.comp (X + C c)).coeff i) = x at h1 ⊢
      induction x using WithTop.recTopCoe with
      | top => exact le_top
      | coe x =>
        rw [← WithTop.coe_add] at h1
        exact WithTop.coe_le_coe.2 (by have := WithTop.coe_le_coe.1 h1; linarith)
    · rw [Polynomial.notMem_support_iff.1 hi, AddValuation.map_zero]
      exact le_top
  · intro H i _
    have h1 := H i
    generalize v ((g.comp (X + C c)).coeff i) = x at h1 ⊢
    induction x using WithTop.recTopCoe with
    | top => simp
    | coe x =>
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by have := WithTop.coe_le_coe.1 h1; linarith)

def IsWeierstrassPoly {A : Type*} [CommRing A] [IsLocalRing A] (W : A[X]) : Prop :=
  W.Monic ∧ ∀ i < W.natDegree, W.coeff i ∈ IsLocalRing.maximalIdeal A

abbrev RootClosure (A : Type*) [CommRing A] [IsDomain A] : Type _ :=
  AlgebraicClosure (FractionRing A)

structure RootSetting (A AO AK : Type*) [CommRing A] [IsDomain A] [CommRing AO] [CommRing AK]
    [IsDomain AK] where

  red : AO →+* A
  red_surjective : Function.Surjective red

  incl : AO →+* AK
  incl_injective : Function.Injective incl

  R : ℝ
  R_pos : 0 < R

  Z : ℝ
  Z_nonneg : 0 ≤ Z

  nuLow : RealValuation AK

  vb : RealValuation A

  ord : RealValuation A

  nu : RealValuation A
  vb_nonneg : ∀ a, 0 ≤ vb a
  ord_nonneg : ∀ a, 0 ≤ ord a
  nu_nonneg : ∀ a, 0 ≤ nu a
  vb_ne_top : ∀ a, a ≠ 0 → vb a ≠ ⊤
  ord_ne_top : ∀ a, a ≠ 0 → ord a ≠ ⊤
  nu_ne_top : ∀ a, a ≠ 0 → nu a ≠ ⊤
  nuLow_ne_top : ∀ e, e ≠ 0 → nuLow e ≠ ⊤

  centre : AK
  nuLow_le_vb : ∀ e : AO, nuLow (incl e) ≤ vb (red e)
  add_le_nu : ∀ (a : A) (s t : ℝ), (s : WithTop ℝ) ≤ vb a → (t : WithTop ℝ) ≤ ord a →
    ((s + Z * t : ℝ) : WithTop ℝ) ≤ nu a

namespace RootSetting

variable {A AO AK : Type*} [CommRing A] [IsDomain A] [CommRing AO] [CommRing AK] [IsDomain AK]
  (S : RootSetting A AO AK)

def nuK (g : AK[X]) : WithTop ℝ :=
  rootGaussValue S.nuLow S.centre S.R g

def Ord (g : A[X]) : WithTop ℝ :=
  rootGaussValue S.ord 0 1 g

def nuKO (g : AO[X]) : WithTop ℝ :=
  S.nuK (g.map S.incl)

def redPoly (g : AO[X]) : A[X] :=
  g.map S.red

def IsNuExtension {F : Type*} [Field F] [Algebra A F] (nuHat : RealValuation F) : Prop :=
  ∀ a : A, nuHat (algebraMap A F a) = S.nu a

end RootSetting

end LargeCharacteristic
