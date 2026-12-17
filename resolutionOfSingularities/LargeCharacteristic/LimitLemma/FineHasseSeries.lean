import Mathlib

noncomputable section

namespace LargeCharacteristic

namespace FineHasseSeries

open MvPowerSeries

variable {σ R R' : Type*} [CommRing R] [CommRing R']

def swapFun (F : MvPowerSeries σ (PowerSeries R)) : PowerSeries (MvPowerSeries σ R) :=
  PowerSeries.mk fun s => (fun e => PowerSeries.coeff s (coeff e F) : MvPowerSeries σ R)

def swapInv (G : PowerSeries (MvPowerSeries σ R)) : MvPowerSeries σ (PowerSeries R) :=
  fun e => PowerSeries.mk fun s => coeff e (PowerSeries.coeff s G)

theorem coeff_coeff_swapFun (F : MvPowerSeries σ (PowerSeries R)) (s : ℕ) (e : σ →₀ ℕ) :
    coeff e (PowerSeries.coeff s (swapFun F)) = PowerSeries.coeff s (coeff e F) := by
  have h := PowerSeries.coeff_mk (R := MvPowerSeries σ R) s
    (fun s => (fun e => PowerSeries.coeff s (coeff e F) : MvPowerSeries σ R))
  unfold swapFun
  erw [h]
  rfl

theorem coeff_coeff_swapInv (G : PowerSeries (MvPowerSeries σ R)) (s : ℕ) (e : σ →₀ ℕ) :
    PowerSeries.coeff s (coeff e (swapInv G)) = coeff e (PowerSeries.coeff s G) := by
  have h : coeff e (swapInv G) = PowerSeries.mk fun s => coeff e (PowerSeries.coeff s G) := rfl
  rw [h, PowerSeries.coeff_mk]

def swap (σ R : Type*) [CommRing R] : MvPowerSeries σ (PowerSeries R) ≃+* PowerSeries (MvPowerSeries σ R) where
  toFun := swapFun
  invFun := swapInv
  left_inv F := by
    ext e s
    rw [coeff_coeff_swapInv, coeff_coeff_swapFun]
  right_inv G := by
    ext s e
    rw [coeff_coeff_swapFun, coeff_coeff_swapInv]
  map_mul' F G := by
    classical
    ext s e
    rw [coeff_coeff_swapFun, MvPowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mul, map_sum]
    simp only [PowerSeries.coeff_mul, MvPowerSeries.coeff_mul, coeff_coeff_swapFun]
    exact Finset.sum_comm
  map_add' F G := by
    ext s e
    simp [coeff_coeff_swapFun]

theorem coeff_coeff_swap (F : MvPowerSeries σ (PowerSeries R)) (s : ℕ) (e : σ →₀ ℕ) :
    coeff e (PowerSeries.coeff s (swap σ R F)) = PowerSeries.coeff s (coeff e F) :=
  coeff_coeff_swapFun F s e

def coefMap (σ : Type*) (θ : R →+* PowerSeries R') : MvPowerSeries σ R →+* PowerSeries (MvPowerSeries σ R') :=
  (swap σ R').toRingHom.comp (MvPowerSeries.map θ)

theorem coeff_coeff_coefMap (θ : R →+* PowerSeries R') (g : MvPowerSeries σ R) (s : ℕ)
    (e : σ →₀ ℕ) :
    coeff e (PowerSeries.coeff s (coefMap σ θ g)) = PowerSeries.coeff s (θ (coeff e g)) := by
  simp [coefMap, coeff_coeff_swap]

end FineHasseSeries

end LargeCharacteristic

end
