import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.RestrictedCoefficientSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def seriesWithCoeffsIn (σ : Type) (S : Subalgebra k K) : Subalgebra k (MvPowerSeries σ K) where
  carrier := {F | HasCoeffsIn (S : Set K) F}
  mul_mem' {F G} hF hG d := by
    classical
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun e _ => Subalgebra.mul_mem _ (hF _) (hG _)
  add_mem' {F G} hF hG d := by
    rw [map_add]
    exact Subalgebra.add_mem _ (hF d) (hG d)
  algebraMap_mem' c d := by
    classical
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact S.algebraMap_mem c
    · exact S.zero_mem

variable {σ : Type} {S : Subalgebra k K}

def restrictCoeffs (F : MvPowerSeries σ K) (h : HasCoeffsIn (S : Set K) F) : MvPowerSeries σ S := fun d => ⟨coeff d F, h d⟩

theorem map_restrictCoeffs (F : MvPowerSeries σ K) (h : HasCoeffsIn (S : Set K) F) :
    map S.val.toRingHom (restrictCoeffs F h) = F := by
  ext d
  rw [coeff_map]
  rfl

theorem hasCoeffsIn_map_val (G : MvPowerSeries σ S) : HasCoeffsIn (S : Set K) (map S.val.toRingHom G) := fun d => by
  rw [coeff_map]
  exact (coeff d G).2

theorem constantCoeff_restrictCoeffs (F : MvPowerSeries σ K) (h : HasCoeffsIn (S : Set K) F) :
    ((constantCoeff (restrictCoeffs F h) : S) : K) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  rfl

theorem hasCoeffsIn_of_mul_eq_one {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hu : (constantCoeff F)⁻¹ ∈ S) (hFG : F * G = 1) : HasCoeffsIn (S : Set K) G := by
  have hne : constantCoeff F ≠ 0 := by
    intro h0
    have := congrArg constantCoeff hFG
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hc : IsUnit (constantCoeff (restrictCoeffs F hF)) := by
    have hmul : constantCoeff (restrictCoeffs F hF) * ⟨_, hu⟩ = 1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, constantCoeff_restrictCoeffs]
      exact mul_inv_cancel₀ hne
    exact ⟨⟨_, _, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  obtain ⟨u, hu'⟩ := (MvPowerSeries.isUnit_iff_constantCoeff).2 hc
  have h1 : F * map S.val.toRingHom (↑u⁻¹ : MvPowerSeries σ S) = 1 := by
    rw [← map_restrictCoeffs F hF, ← hu', ← map_mul, Units.mul_inv, map_one]
  have : G = map S.val.toRingHom (↑u⁻¹ : MvPowerSeries σ S) := by
    calc G = (map S.val.toRingHom (↑u⁻¹ : MvPowerSeries σ S) * F) * G := by
          rw [mul_comm _ F, h1, one_mul]
      _ = _ := by rw [mul_assoc, hFG, mul_one]
  rw [this]
  exact hasCoeffsIn_map_val _

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.RestrictedCoefficientSeries
