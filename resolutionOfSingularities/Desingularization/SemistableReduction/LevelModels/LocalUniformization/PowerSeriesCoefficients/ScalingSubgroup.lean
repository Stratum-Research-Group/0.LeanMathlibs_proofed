import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_one (R : Subalgebra vk.integer K) : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_C (R : Subalgebra vk.integer K) {x : K} (hx : x ∈ R) : HasCoeffsIn (R : Set K) (C x : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact R.zero_mem

theorem hasCoeffsIn_mul (R : Subalgebra vk.integer K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_sub (R : Subalgebra vk.integer K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F - G) := by
  intro d
  rw [map_sub]
  exact R.sub_mem (hF _) (hG _)

theorem span_self (R : Subalgebra vk.integer K) : span R (R : Set K) = R := by
  apply Set.Subset.antisymm
  · intro x hx
    let S : Submodule R K :=
      { carrier := (R : Set K)
        add_mem' := fun ha hb => R.add_mem ha hb
        zero_mem' := R.zero_mem
        smul_mem' := fun r x hx => by
          rw [Algebra.smul_def]
          exact R.mul_mem r.2 hx }
    have : Submodule.span R (R : Set K) ≤ S := Submodule.span_le.mpr fun y hy => hy
    exact this hx
  · intro x hx
    exact Submodule.subset_span hx

def integralUnitSubgroup (R : Subalgebra vk.integer K) : Subgroup (MvPowerSeries σ K)ˣ where
  carrier := {U | HasCoeffsIn (R : Set K) (U : MvPowerSeries σ K) ∧ HasCoeffsIn (R : Set K) ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) ∧
    constantCoeff (U : MvPowerSeries σ K) = 1}
  one_mem' := ⟨hasCoeffsIn_one R, by simpa using hasCoeffsIn_one R, by simp⟩
  mul_mem' := by
    rintro U V ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using hasCoeffsIn_mul R h1 h1'
    · simpa [mul_inv_rev] using hasCoeffsIn_mul R h2' h2
    · simp [h3, h3']
  inv_mem' := by
    rintro U ⟨h1, h2, h3⟩
    refine ⟨h2, by simpa using h1, ?_⟩
    have := congrArg (fun F => constantCoeff F) U.inv_mul
    simp only [map_mul, map_one, h3, mul_one] at this
    exact this

def scalingSubgroup (τ : PowerSeriesHom vk K σ) (R : Subalgebra vk.integer K) : Subgroup Kˣ where
  carrier := {x | ∃ U ∈ integralUnitSubgroup (σ := σ) R, τ (x : K) = C (x : K) * (U : MvPowerSeries σ K)}
  one_mem' := ⟨1, (integralUnitSubgroup R).one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨U, hU, hx⟩ ⟨V, hV, hy⟩
    refine ⟨U * V, (integralUnitSubgroup R).mul_mem hU hV, ?_⟩
    simp only [Units.val_mul, map_mul, hx, hy]
    ring
  inv_mem' := by
    rintro x ⟨U, hU, hx⟩
    refine ⟨U⁻¹, (integralUnitSubgroup R).inv_mem hU, ?_⟩
    have h1 : τ ((x⁻¹ : Kˣ) : K) * τ (x : K) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h2 : (C (x : K) : MvPowerSeries σ K) * C ((x⁻¹ : Kˣ) : K) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have h3 : (U : MvPowerSeries σ K) * ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = 1 := U.mul_inv
    calc τ ((x⁻¹ : Kˣ) : K) = τ ((x⁻¹ : Kˣ) : K) * ((C (x : K) * C ((x⁻¹ : Kˣ) : K)) *
          ((U : MvPowerSeries σ K) * ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K))) := by rw [h2, h3]; simp
      _ = (τ ((x⁻¹ : Kˣ) : K) * τ (x : K)) * (C ((x⁻¹ : Kˣ) : K) *
          ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)) := by rw [hx]; ring
      _ = _ := by rw [h1, one_mul]

theorem scalesByUnit_of_mem_scalingSubgroup {τ : PowerSeriesHom vk K σ} {R : Subalgebra vk.integer K} {x : Kˣ} (h : x ∈ scalingSubgroup τ R) : ScalesByUnit (R : Set K) τ (x : K) := by
  obtain ⟨U, ⟨h1, -, h3⟩, hx⟩ := h
  exact ⟨U, h1, h3, hx⟩

theorem mem_scalingSubgroup_of_scalesByUnit (hA : CoeffSpanProperties vk) {τ : PowerSeriesHom vk K σ} {R : Subalgebra vk.integer K} {x : Kˣ} (h : ScalesByUnit (R : Set K) τ (x : K)) :
    x ∈ scalingSubgroup τ R := by
  obtain ⟨u, hu, hu1, hx⟩ := h
  have hU : IsUnitIn R (constantCoeff u) := by
    rw [hu1]; exact ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩
  obtain ⟨hi, hmi⟩ := hA.coefIn_inv hu hU
  exact ⟨⟨u, u⁻¹, hmi, by rw [mul_comm]; exact hmi⟩, ⟨hu, hi, hu1⟩, hx⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
