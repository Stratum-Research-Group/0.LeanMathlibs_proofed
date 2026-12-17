import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.QuotientByConstantUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

export Desingularization.SemistableReduction.TerminalPresentations.BallFamilies (seriesWithCoeffsIn C_mem_seriesWithCoeffsIn exists_isFieldOfDefinition_coeff_mem_of_constantCoeff)

theorem hasCoeffsInFieldOfDefinition_weightedPowerSum (τ : PowerSeriesHom vk K' σ) (hτ : IsDeformationMap τ) (h : MapsFieldOfDefinitionToPowerSeries vk τ) (S : Subalgebra vk.integer K')
    (c : ℕ → MvPowerSeries σ K') (hc : ∀ j, c j ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra S σ) (Z : MvPowerSeries σ K') (a w : K') (hw : w ≠ 0)
    (hZ : τ a = C a + C w * Z) (n : ℕ) : HasCoeffsInFieldOfDefinition vk (weightedPowerSum c Z n) := by
  classical
  have hpoly : ∀ j, ∃ p : MvPolynomial σ K', (p : MvPowerSeries σ K') = c j := fun j => polynomialSubalgebra_le_polynomials S (hc j)
  choose p hp using hpoly
  obtain ⟨L, hL, hH, hτL⟩ := exists_isFieldOfDefinition_coeff_mem_of_constantCoeff τ hτ h
    (insert a (insert w ((Finset.range (n + 1)).biUnion fun j => (p j).support.image fun d => (p j).coeff d)))
  have ha : a ∈ L := hH _ (Finset.mem_insert_self _ _)
  have hwL : w ∈ L := hH _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcL : ∀ j ∈ Finset.range (n + 1), c j ∈ seriesWithCoeffsIn L σ := by
    intro j hj d
    rw [← hp j, MvPolynomial.coeff_coe]
    by_cases h0 : (p j).coeff d = 0
    · rw [h0]; exact zero_mem _
    · exact hH _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨j, hj, Finset.mem_image.2 ⟨d, MvPolynomial.mem_support_iff.2 h0, rfl⟩⟩)))
  have hZL : Z ∈ seriesWithCoeffsIn L σ := by
    have e : Z = C w⁻¹ * (τ a - C a) := by
      rw [hZ, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, one_mul]
    rw [e]
    exact mul_mem (C_mem_seriesWithCoeffsIn (inv_mem hwL)) (sub_mem (hτL a ha) (C_mem_seriesWithCoeffsIn ha))
  have hY : weightedPowerSum c Z n ∈ seriesWithCoeffsIn L σ := by
    rw [weightedPowerSum]
    exact sum_mem fun j hj => mul_mem
      (hcL (j + 1) (Finset.mem_range.2 (Nat.succ_lt_succ (Finset.mem_range.1 hj)))) (pow_mem hZL j)
  exact ⟨L, hL, hY⟩

namespace RescaledExtensionHypotheses
variable {q : PowerSeriesHom vk K σ} {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : PowerSeriesHom vk K' σ} (Cx : RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ)
include Cx

theorem mapsFieldOfDefinitionToPowerSeries (hq : MapsFieldOfDefinitionToPowerSeries vk q) : MapsFieldOfDefinitionToPowerSeries vk ψ := by
  classical
  obtain ⟨K₀, hK₀, hqK⟩ := hq
  have hv : v ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range ![v]) :=
    Subfield.subset_closure (Or.inr ⟨0, rfl⟩)
  refine mapsFieldOfDefinitionToPowerSeries_of_generators ψ Cx.hψ.1
    (isFieldOfDefinition_cube vk i (Fin 1) ![v] (fun _ => 1) ⟨fun _ => Nat.one_pos, Cx.H.1, Cx.H.2⟩ K₀ hK₀)
    ((i : K → K') '' (K₀ : Set K) ∪ Set.range ![v]) le_rfl ?_
  rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩) d
  · rw [Cx.hψ.2.1]
    exact mul_mem (pow_mem hv _) (Subfield.subset_closure (Or.inl ⟨_, hqK f hf d, rfl⟩))
  · have e : (![v] : Fin 1 → K') a = v := by fin_cases a; rfl
    rw [e, Cx.hψ.2.2, coeff_C]; split_ifs
    · exact hv
    · exact zero_mem _

theorem isInHenselization (R' : Subalgebra vk.integer K')
    (hSR : Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) ≤ R')
    (hu : v / i h ^ N ∈ nonunitsIn R') (hq : MapsFieldOfDefinitionToPowerSeries vk q) :
    IsInHenselization R' (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) ψ := by
  classical
  refine ⟨hSR, Cx.mapsCoeffsInto_adjoin, _, _, 1, monicRelation Cx.clearedCoeff
    (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree,
    Cx.weightedPowerSum_mem_mvPowerSeriesCoeffsIn, monicRelation_monic _ _ Cx.one_le_relationDegree, coeff_monicRelation_mem _ _ _ Cx.clearedCoeff_mem_polynomialSubalgebra, monicRelation_eval_weightedPowerSum _ _ _ Cx.one_le_relationDegree Cx.scaledDisplacement_mul_weightedPowerSum, ?_,
    Cx.clearedCoeff_mem_polynomialSubalgebra 1, Subalgebra.one_mem _, ⟨0, by rw [coeff_one, if_pos rfl]; exact isUnitIn_one R'⟩,
    Cx.hasCoeffsIn_nonunitsIn_weightedPowerSum_sub hSR hu, ?_⟩
  · exact ⟨0, by rw [coeff_zero_eq_constantCoeff_apply, Cx.constantCoeff_derivative_monicRelation_eval]; exact isUnitIn_one R'⟩
  · refine ⟨fun f hf => ?_, hasCoeffsInFieldOfDefinition_weightedPowerSum ψ Cx.hψ.1 (Cx.mapsFieldOfDefinitionToPowerSeries hq) _ _ Cx.clearedCoeff_mem_polynomialSubalgebra _ _ _
      (mul_ne_zero Cx.scale_ne_zero Cx.map_derivative_eval_ne_zero) Cx.map_eq_C_add_C_mul_scaledDisplacement _⟩
    obtain ⟨P₁, h1, P₂, h2, hP, he⟩ := Cx.le_comap_quotientByConstUnitSubalgebra R' hf
    exact ⟨P₁, h1, P₂, h2, ⟨0, by rw [coeff_zero_eq_constantCoeff_apply]; exact hP⟩, he⟩

end RescaledExtensionHypotheses

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
