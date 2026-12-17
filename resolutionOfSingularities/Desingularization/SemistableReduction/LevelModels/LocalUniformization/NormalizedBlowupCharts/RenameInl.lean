import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LaurentMonomialRescaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.EtaleBallInvarianceGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasSubst_X_inl (σ υ : Type) [Finite σ] :
    HasSubst (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
  hasSubst_of_constantCoeff_zero (fun l => by simp)

noncomputable def renameInlMap (i : K →ₐ[k] K') (σ υ : Type) [Finite σ] :
    MvPowerSeries σ K →ₐ[k] MvPowerSeries (σ ⊕ υ) K' :=
  ((substAlgHom (hasSubst_X_inl (K' := K') σ υ)).restrictScalars k).comp (mapAlgHom i)

variable (i : K →ₐ[k] K') {σ υ : Type} [Finite σ]

theorem renameInlMap_apply (F : MvPowerSeries σ K) :
    renameInlMap i σ υ F = subst (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) (MvPowerSeries.map (i : K →+* K') F) := by
  simp [renameInlMap, mapAlgHom_apply]

theorem renameInlMap_C (f : K) : renameInlMap i σ υ (C f) = C (i f) := by
  rw [renameInlMap_apply, map_C, subst_C]; rfl

theorem renameInlMap_X (l : σ) : renameInlMap i σ υ (X l) = X (Sum.inl l) := by
  rw [renameInlMap_apply, map_X, subst_X (hasSubst_X_inl σ υ)]

theorem constantCoeff_renameInlMap (F : MvPowerSeries σ K) : constantCoeff (renameInlMap i σ υ F) = i (constantCoeff F) := by
  rw [renameInlMap_apply, PushedValuationInvariant.constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_X_inl σ υ) (fun l => by simp), constantCoeff_map]; rfl

theorem hasCoeffsIn_renameInlMap (hSA : CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {S' : Subalgebra vk.integer K'} (hS : ∀ g ∈ S, i g ∈ S')
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) : HasCoeffsIn (S' : Set K') (renameInlMap i σ υ F) := by
  have h1 : HasCoeffsIn (span S' {1}) (MvPowerSeries.map (i : K →+* K') F) := by
    intro d
    rw [coeff_map, mem_span_singleton]
    exact ⟨_, hS _ (hF d), by rw [mul_one]; rfl⟩
  have hnc : HasCoeffsInWithoutConstant (S' : Set K') (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
    fun l => ⟨BallGaussPointProperties.hasCoeffsIn_X S' _, by simp⟩
  have h2 := hSA.coefIn_subst hnc h1
  intro d
  rw [renameInlMap_apply]
  obtain ⟨a, ha, e⟩ := mem_span_singleton.1 (h2 d)
  rw [e, mul_one]; exact ha

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
