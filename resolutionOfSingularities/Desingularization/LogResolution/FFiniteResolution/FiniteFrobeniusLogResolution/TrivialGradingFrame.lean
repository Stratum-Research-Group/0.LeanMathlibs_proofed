import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryVariety
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SncTransverseResolution
import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularParametersOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealBoundedCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.InitialFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RelativeResolutionInitialFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RankZeroGradingPullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MulInverseIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupValuativeSpace
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

namespace TrivialGrading
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isHomogeneousIdeal_trivialGrading {X : BirationalSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) : (FunctionFieldModels.trivialGrading : TorusGrading k K 0).IsHomogeneousIdeal X J := by
  intro A hA _ hsub
  obtain ⟨S0, -, hSA, -, hS⟩ := hJ A hA hsub
  exact ⟨S0, hSA, fun _ _ => ⟨0, Submodule.mem_top⟩, hS⟩

theorem isCoveredByGradedCharts_trivialGrading {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : (FunctionFieldModels.trivialGrading : TorusGrading k K 0).IsCoveredByGradedCharts X := by
  obtain ⟨s, -, -, hch, hW⟩ := hX.1
  intro R hR
  have hR' : R ∈ ⋃ A ∈ s, spec A := hW ▸ hR
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hch A hA, FunctionFieldModels.TrivialGrading.isGradedSubalgebra_trivialGrading A, hRA, ?_⟩
  show spec A ⊆ X
  rw [hW]
  exact Set.subset_biUnion_of_mem (u := spec) hA
end TrivialGrading

theorem principalBoundaryVarietyIsFrame (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : PrincipalBoundaryVarietyIsFrame k := by
  intro K _ _ X π n hS hn
  let F : TorusVarietyWithBoundary k K 0 := TorusVarietyWithBoundary.mk X FunctionFieldModels.trivialGrading π hS.var (TrivialGrading.isCoveredByGradedCharts_trivialGrading hS.var) hS.idl
    (TrivialGrading.isHomogeneousIdeal_trivialGrading hS.idl) hS.good
  have pp : BoundaryIdealPrincipal F := hS.pr
  have hps : ∀ R ∈ X, pullback X π R = π R := fun R hR => FunctionFieldModels.ValuationCenters.pullback_eq_of_mem hS.var hS.idl hR
  refine ⟨F, pp, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact FunctionFieldModels.effectiveDimension_toNat_le_of_trdeg_le _ n hn
  · intro J hJ hOff
    refine ⟨⟨hJ, TrivialGrading.isHomogeneousIdeal_trivialGrading hJ, ?_⟩, fun m hm => by simp [FunctionFieldModels.trivialChain] at hm⟩
    intro R hR
    show pullback X π R ⊆ radicalIn R (J R)
    rw [hps R hR]
    exact MinorsIdealIsStable.isCosupportedIn_of_one_mem (BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (BirationalSubalgebras.StructuralProperties.varietyProperties k) hS.var hJ hS.idl hOff R hR
  · intro J h
    refine ⟨h.1.1, ?_⟩
    intro R hR h1
    have h2 : (1 : K) ∈ pullback X π R := by rw [hps R hR]; exact h1
    obtain ⟨-, m, hm⟩ := h.1.2.2 R hR h2
    rw [one_pow, FunctionFieldModels.ValuationCenters.spanIn_idealSheaf_eq hS.var h.1.1 hR] at hm
    exact hm
  · intro J R hR p hp
    rcases hp with rfl | ⟨m, hm, -⟩
    · intro f hf
      show ∀ d : Fin 0 →₀ ℕ, MvPowerSeries.coeff d (MvPowerSeries.C f : MvPowerSeries (Fin 0) K) ∈ J R
      intro d
      rw [Subsingleton.elim d 0, MvPowerSeries.coeff_zero_C]
      exact hf
    · simp [FunctionFieldModels.trivialChain] at hm

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
