import LargeCharacteristic.CentreFacts
import LargeCharacteristic.GaugeFacts
import LargeCharacteristic.PBasis
import LargeCharacteristic.Foundations.Hasse

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

structure Setting (p n : ℕ) where

  k : Type u

  K' : Type u
  [instField : Field k]
  [instCharP : CharP k p]
  [instSepClosed : IsSepClosed k]
  [instFieldK' : Field K']
  [instAlgO : Algebra (PowerSeries k) K']
  [instAlgK : Algebra (LaurentSeries k) K']
  [instTower : IsScalarTower (PowerSeries k) (LaurentSeries k) K']
  [instFinite : FiniteDimensional (LaurentSeries k) K']
  [instSeparable : Algebra.IsSeparable (LaurentSeries k) K']

  xi : Fin n → K'
  xi_isIntegral : ∀ i, IsIntegral (PowerSeries k) (xi i)
  xi_nonunit : ∀ i (y : K'), IsIntegral (PowerSeries k) y → xi i * y ≠ 1

  centre : Centre (Fin n) K'

attribute [instance] Setting.instField Setting.instCharP Setting.instSepClosed
  Setting.instFieldK' Setting.instAlgO Setting.instAlgK Setting.instTower Setting.instFinite
  Setting.instSeparable

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

abbrev Lam : Type u := MvPowerSeries (Fin n) (PowerSeries S.k)

abbrev BB : Type u := MvPowerSeries (Fin n) S.K'

abbrev Ser : Type u := MvPowerSeries (Fin n) S.k

def red : S.Lam →+* S.Ser :=
  MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k))

structure IsExpansion (φ : S.Lam →+* S.BB) : Prop where
  apply_C : ∀ a : PowerSeries S.k, φ (C a) = C (algebraMap (PowerSeries S.k) S.K' a)
  apply_X : ∀ i, φ (X i) = C (S.xi i) + X i
  isIntegral_coeff : ∀ (g : S.Lam) (e : Fin n →₀ ℕ),
    IsIntegral (PowerSeries S.k) (coeff e (φ g))

open Classical in

def io : S.Lam →+* S.BB :=
  if h : ∃ φ, S.IsExpansion φ then h.choose
  else MvPowerSeries.map (algebraMap (PowerSeries S.k) S.K')

def ev (g : S.Lam) : S.K' :=
  constantCoeff (S.io g)

def nuK (g : S.Lam) : ℝ≥0∞ :=
  S.centre.value (S.io g)

def idealL (a : ℝ) : Ideal S.Lam :=
  Ideal.comap S.io (S.centre.ideal a)

def Fbar (a : ℝ) : Ideal S.Ser :=
  Ideal.map S.red (S.idealL a)

def ubar (h : S.Ser) : ℝ≥0∞ :=
  ⨆ (a : ℝ≥0) (_ : h ∈ S.Fbar a), (a : ℝ≥0∞)

def maxWeight : ℝ :=
  ⨆ i, S.centre.w i

def Dominates (V : Centre (Fin n) S.k) : Prop :=
  ∀ a : ℝ, 0 ≤ a → S.Fbar a ≤ V.ideal a

def defect (T : Fin n → S.Ser) : ℝ :=
  ∑ i, S.centre.w i - ∑ i, (S.ubar (T i)).toReal

def IsCoordinates (Xc : Fin n → S.Lam) : Prop :=
  IsParameters (fun i => S.red (Xc i))

def recentred (Xc : Fin n → S.Lam) (i : Fin n) : S.BB :=
  S.io (Xc i) - C (S.ev (Xc i))

def HasGoodReduction : Prop :=
  ∃ Xc : Fin n → S.Lam, S.IsCoordinates Xc ∧ (∀ i, 0 < S.centre.w i → S.ev (Xc i) = 0) ∧
    ∃ C' : Centre (Fin n) S.K', C'.Y = S.recentred Xc ∧ C'.w = S.centre.w ∧ S.centre.Equiv C'

end Setting

def hasseDerivRing {σ R : Type*} [CommSemiring R] [Fintype σ] (μ : σ →₀ ℕ)
    (g : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun e => (∏ s, (((e s + μ s).choose (μ s) : ℕ) : R)) * coeff (e + μ) g

end LimitLemma

end LargeCharacteristic

end
