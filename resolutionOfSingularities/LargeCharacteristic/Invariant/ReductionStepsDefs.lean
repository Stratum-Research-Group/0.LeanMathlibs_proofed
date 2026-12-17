import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.LimitLemma.Setting
import LargeCharacteristic.LimitLemma.CentreValuation
import LargeCharacteristic.LimitLemma.RootSetting
import LargeCharacteristic.LimitLemma.ProjectedData
import LargeCharacteristic.LimitLemma.GoodReduction
import LargeCharacteristic.LimitLemma.TauLemma

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma
open scoped ENNReal

universe u

def reductionShift {σ k : Type*} [Fintype σ] [Field k] (V : Centre σ k) (Z : ℝ) (hZ : 0 ≤ Z) :
    Centre σ k :=
  ⟨V.Y, fun s => V.w s + Z, V.isParameters, fun s => add_nonneg (V.nonneg s) hZ⟩

def reductionPlusCentre {k : Type*} [Field k] {m : ℕ} (V : Centre (Fin (m + 1)) k)
    (a : MvPowerSeries (Fin (m + 1)) k) (ha : MvPowerSeries.constantCoeff a = 0)
    (w' : Fin (m + 1) → ℝ) (hw' : ∀ s, 0 ≤ w' s) : Centre (Fin (m + 2)) k :=
  ⟨Fin.cons (MvPowerSeries.X 0 - tailEmb k (m + 1) a) (fun s => tailEmb k (m + 1) (V.Y s)),
    Fin.cons 1 w', isParameters_cons_sub V.isParameters ha, by
      intro s
      refine Fin.cases ?_ (fun j => ?_) s
      · simp
      · simpa using hw' j⟩

variable {p m N : ℕ} [Fact p.Prime] {ι : Type*}

def plusSetting (S : Setting.{u} p (m + 1)) (ct : S.BB)
    (hint : IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → MvPowerSeries.constantCoeff ct * y ≠ 1) :
    Setting.{u} p (m + 2) where
  k := S.k
  K' := S.K'
  xi := Fin.cons (MvPowerSeries.constantCoeff ct) S.xi
  xi_isIntegral i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hint
    · simpa using S.xi_isIntegral j
  xi_nonunit i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hnu
    · simpa using S.xi_nonunit j
  centre := ⟨Fin.cons (MvPowerSeries.X 0 - tailEmb S.K' (m + 1)
      (ct - MvPowerSeries.C (MvPowerSeries.constantCoeff ct)))
      (fun s => tailEmb S.K' (m + 1) (S.centre.Y s)), Fin.cons 1 S.centre.w,
    isParameters_cons_sub S.centre.isParameters (by simp), by
      intro s
      refine Fin.cases ?_ (fun j => ?_) s
      · simp
      · simpa using S.centre.nonneg j⟩

def HasGoodReductionTranslation {n : ℕ} (S : Setting.{u} p n) (F : MonicSystem S.Lam ι)
    (c : ι → S.BB) : Prop :=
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
            ∏ s, Xc s ^ b s = h}

end MonicSystem

end LargeCharacteristic

end
