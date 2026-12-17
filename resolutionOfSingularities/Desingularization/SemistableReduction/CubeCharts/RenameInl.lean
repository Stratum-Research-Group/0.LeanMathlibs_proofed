import Desingularization.SemistableReduction.CubeCharts.TaylorRescaledSubstitution
import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensionBallInvariance
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]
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
  rw [renameInlMap_apply, FamiliesPreservePushedValuation.constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_X_inl σ υ) (fun l => by simp), constantCoeff_map]; rfl

theorem hasCoeffsIn_renameInlMap (hSA : CoeffSpanProperties k) {S : Subalgebra k K} {S' : Subalgebra k K'} (hS : ∀ g ∈ S, i g ∈ S')
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) : HasCoeffsIn (S' : Set K') (renameInlMap i σ υ F) := by
  have h1 : HasCoeffsIn (Desingularization.LogRegularModels.spanIn S' {1}) (MvPowerSeries.map (i : K →+* K') F) := by
    intro d
    rw [coeff_map, mem_spanIn_singleton]
    exact ⟨_, hS _ (hF d), by rw [mul_one]; rfl⟩
  have hnc : HasZeroConstantCoeffIn (S' : Set K') (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
    fun l => ⟨BallGaussPointProperties.hasCoeffsIn_X S' _, by simp⟩
  have h2 := hSA.coefIn_subst hnc h1
  intro d
  rw [renameInlMap_apply]
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton.1 (h2 d)
  rw [e, mul_one]; exact ha

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
