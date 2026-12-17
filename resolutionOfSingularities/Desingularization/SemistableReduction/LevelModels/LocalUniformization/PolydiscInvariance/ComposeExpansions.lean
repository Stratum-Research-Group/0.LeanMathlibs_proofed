import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CorrectionSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

theorem rescale_C (a : σ → K) (c : K) : rescale a (C c : MvPowerSeries σ K) = C c := by
  classical
  ext n; rw [coeff_rescale, coeff_C]; split_ifs with h
  · subst h; simp
  · simp

theorem rescale_X (a : σ → K) (i : σ) : rescale a (X i : MvPowerSeries σ K) = C (a i) * X i := by
  classical
  ext n; rw [coeff_rescale, coeff_C_mul, coeff_X]; split_ifs with h
  · subst h; simp
  · simp

theorem rescaleBy_apply_of_isTranslationBy {q φ : PowerSeriesHom vk K σ} {x : σ → K} {ε : σ → Bool} {u : K} (hTr : IsTranslationBy q x ε X 1)
    (hφ : ∀ f, φ f = rescaleBy (fun _ => u) q f) (i : σ) :
    φ (x i) = if ε i then C (x i) * (1 + C u * X i) else C (x i) + C u * X i := by
  rw [hφ]; show rescale (fun _ => u) (q (x i)) = _
  rw [hTr i]; split_ifs <;> simp only [map_mul, map_add, map_one, rescale_C, rescale_X, one_mul]

theorem composeExpansions_eq_coeffwiseMapHom (α : PowerSeriesHom vk K σ') (φ : PowerSeriesHom vk K σ) (f : K) :
    composeExpansions α φ f = coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f) := rfl

theorem composeExpansions_sumComm_eq_coeffwiseMapSwap (α : PowerSeriesHom vk K σ') (φ : PowerSeriesHom vk K σ) (f : K) :
    (fun d => composeExpansions φ α f (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d)) =
      coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f) := by
  ext d
  show composeExpansions φ α f _ = coeff d (coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f))
  rw [coeff_coeffwiseMapSwap]
  show coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d)).1
    (φ (coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d)).2 (α f))) = _
  rw [splitMonomial_equivMapDomain_sumComm]; rfl

theorem hasCoeffsIn_X (R : Subalgebra vk.integer K) {ι : Type} (j : ι) : HasCoeffsIn (R : Set K) (X j : MvPowerSeries ι K) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_rename_inlEmbedding {R : Subalgebra vk.integer K} {A : MvPowerSeries σ' K} (hA : HasCoeffsIn (R : Set K) A) :
    HasCoeffsIn (R : Set K) (rename (inlEmbedding σ' σ) A) := by
  classical
  intro d; rw [coeff_rename_inlEmbedding]; split_ifs
  · exact hA _
  · exact R.zero_mem

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
