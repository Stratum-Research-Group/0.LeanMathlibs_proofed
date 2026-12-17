import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.LogRegularAtCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SeparablePthPowers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranslationBallPreservation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionBallInvariance
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasSubst_X_inl (σ υ : Type) [Finite σ] :
    HasSubst (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
  hasSubst_of_constantCoeff_zero (fun l => by simp)

noncomputable def renameInlMap (i : K →ₐ[k] K') (σ υ : Type) [Finite σ] :
    MvPowerSeries σ K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ υ) K' :=
  ((substAlgHom (hasSubst_X_inl (K' := K') σ υ)).restrictScalars (⊥ : Subfield k)).comp
    (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) (MvPowerSeries.map (i : K →+* K')))

variable (i : K →ₐ[k] K') {σ υ : Type} [Finite σ]

theorem mapInl_apply (F : MvPowerSeries σ K) :
    renameInlMap i σ υ F = subst (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K'))
      (MvPowerSeries.map (i : K →+* K') F) := by
  simp [renameInlMap, mapAlgHom_apply]

theorem mapInl_C (f : K) : renameInlMap i σ υ (C f) = C (i f) := by
  rw [mapInl_apply, map_C, subst_C]
  rfl

theorem mapInl_X (l : σ) : renameInlMap i σ υ (X l) = X (Sum.inl l) := by
  rw [mapInl_apply, map_X, subst_X (hasSubst_X_inl σ υ)]

theorem constantCoeff_mapInl (F : MvPowerSeries σ K) :
    constantCoeff (renameInlMap i σ υ F) = i (constantCoeff F) := by
  rw [mapInl_apply, PushedValuationIsInvariant.constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_X_inl σ υ) (fun l => by simp), constantCoeff_map]
  rfl

theorem hasCoeffsIn_mapInl (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {S' : Subalgebra k K'}
    (hS : ∀ g ∈ S, i g ∈ S')
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) :
    HasCoeffsIn (S' : Set K') (renameInlMap i σ υ F) := by
  have h1 : HasCoeffsIn (spanIn S' {1}) (MvPowerSeries.map (i : K →+* K') F) := by
    intro d
    rw [coeff_map, mem_spanIn_singleton]
    exact ⟨_, hS _ (hF d), by rw [mul_one]; rfl⟩
  have hnc : HasZeroConstantCoeffIn (S' : Set K')
      (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
    fun l => ⟨BallPushProperties.hasCoeffsIn_X S' _, by simp⟩
  have h2 := hSA.coefIn_subst hnc h1
  intro d
  rw [mapInl_apply]
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton.1 (h2 d)
  rw [e, mul_one]
  exact ha

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
