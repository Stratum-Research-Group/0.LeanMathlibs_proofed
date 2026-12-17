import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ContractionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PointCorrespondence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealValuation
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace BallRepresentatives.RestrictedVariables

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

open Classical

def SupportedIn (S : Set σ) (d : σ →₀ ℕ) : Prop := ∀ i, d i ≠ 0 → i ∈ S

noncomputable def restrictVars (S : Set σ) (F : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d => if SupportedIn S d then coeff d F else 0

theorem coeff_restrictVars (S : Set σ) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (restrictVars S F) = if SupportedIn S d then coeff d F else 0 := rfl

theorem supportedIn_add_iff {S : Set σ} {a b : σ →₀ ℕ} : SupportedIn S (a + b) ↔ SupportedIn S a ∧ SupportedIn S b := by
  constructor
  · intro h
    refine ⟨fun i hi => h i ?_, fun i hi => h i ?_⟩ <;> simp only [Finsupp.coe_add, Pi.add_apply] <;> omega
  · rintro ⟨ha, hb⟩ i hi
    simp only [Finsupp.coe_add, Pi.add_apply] at hi
    by_cases h : a i = 0
    · exact hb i (by omega)
    · exact ha i h

theorem supportedIn_zero (S : Set σ) : SupportedIn S (0 : σ →₀ ℕ) := fun _ hi => absurd rfl hi

theorem supportedIn_single {S : Set σ} {i : σ} (hi : i ∈ S) (n : ℕ) : SupportedIn S (Finsupp.single i n) := by
  intro l hl
  rw [Finsupp.single_apply] at hl
  split_ifs at hl with h
  · exact h ▸ hi
  · exact absurd rfl hl

noncomputable def restrictVarsAlgHom (S : Set σ) : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K where
  toFun := restrictVars S
  map_one' := by
    ext d
    rw [coeff_restrictVars, coeff_one]
    split_ifs <;> simp_all [supportedIn_zero]
  map_mul' F G := by
    ext d
    rw [coeff_restrictVars, coeff_mul, coeff_mul]
    split_ifs with hd
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp] at hd
      rw [coeff_restrictVars, coeff_restrictVars, if_pos (supportedIn_add_iff.1 hd).1, if_pos (supportedIn_add_iff.1 hd).2]
    · refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_restrictVars, coeff_restrictVars]
      split_ifs with h1 h2
      · exact absurd (hp ▸ supportedIn_add_iff.2 ⟨h1, h2⟩) hd
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  map_zero' := by
    ext d; rw [coeff_restrictVars]; simp
  map_add' F G := by
    ext d; rw [coeff_restrictVars, map_add, map_add, coeff_restrictVars, coeff_restrictVars]; split_ifs <;> simp
  commutes' c := by
    ext d
    rw [coeff_restrictVars, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs <;> simp_all [supportedIn_zero]

theorem coeff_restrictVarsAlgHom (S : Set σ) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (restrictVarsAlgHom (k := k) S F) = if SupportedIn S d then coeff d F else 0 := rfl

theorem restrictVarsAlgHom_C (S : Set σ) (a : K) : restrictVarsAlgHom (k := k) S (C a) = C a := by
  ext d
  rw [coeff_restrictVarsAlgHom, coeff_C]
  split_ifs <;> simp_all [supportedIn_zero]

theorem restrictVarsAlgHom_X_of_mem {S : Set σ} {i : σ} (hi : i ∈ S) : restrictVarsAlgHom (k := k) (K := K) S (X i) = X i := by
  classical
  ext d
  have hs := supportedIn_single (S := S) hi 1
  rw [coeff_restrictVarsAlgHom, coeff_X]
  split_ifs <;> simp_all

theorem restrictVarsAlgHom_X_of_not_mem {S : Set σ} {i : σ} (hi : i ∉ S) : restrictVarsAlgHom (k := k) (K := K) S (X i) = 0 := by
  classical
  ext d
  have hs : ¬ SupportedIn S (Finsupp.single i 1) := fun h => hi (h i (by simp))
  rw [coeff_restrictVarsAlgHom, coeff_X, map_zero]
  split_ifs <;> simp_all

theorem hasCoeffsIn_restrictVarsAlgHom (S : Set σ) {M : Set K} (h0 : (0 : K) ∈ M) {F : MvPowerSeries σ K}
    (hF : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn M F) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn M (restrictVarsAlgHom (k := k) S F) := by
  classical
  intro d
  rw [coeff_restrictVarsAlgHom]
  split_ifs
  · exact hF d
  · exact h0

end BallRepresentatives.RestrictedVariables

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
