import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelProperties
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SncLevelIdealBlowup
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LevelBlowup
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalLevelIdeal
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelOfLevelBlowup
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.NormalizedBlowupComp
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryNormalizedBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
universe u

theorem existsLogRegularModelContainingSncPoints_of_hasRelativeResolution (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)
    (hAll : ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE k n) : ExistsLogRegularModelContainingSncPoints k n := by
  intro K _ _ F pp htr
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k
  have hS : PrincipalBoundaryVariety F.X F.π := ⟨F.var, F.idl, pp, F.reg⟩
  obtain ⟨I₁, σ, N, hI₁, hOff₁, hS₁, hσ, hσpr, hσoff, hσgood, hN, hkeep⟩ :=
    existsBlowupWithSncLevelIdeal_of_relativeResolution k p n hAll K F.X F.π htr hS
  have h2 : ExistsLogRegularModelContaining k n := existsLogRegularModelContaining_of_levelBlowupProperties k n (levelBlowupProperties k p) (logRegularModelOfPrincipalLevelIdeal_of_relRes k p n (hAll n))
  obtain ⟨I₂, hI₂, hOff₂, hgood₂, hG⟩ := h2 K (normalizedBlowup F.X I₁) (pullback F.X F.π) σ
    {R | R ∈ F.X ∧ IsSimpleNormalCrossingsAt F.π R} N htr hS₁ hσ hσpr hσoff hσgood hN
    (fun R hR => (hkeep R hR.1 hR.2).1) (fun R hR => (hkeep R hR.1 hR.2).2)
  obtain ⟨J, hJ, hJoff, heq⟩ := normalizedBlowupCompIsNormalizedBlowup k K F.X F.π I₁ I₂ F.var F.idl hI₁ hOff₁ hI₂ hOff₂
  have hBlowupBoundary := (normalizedBlowupPreservesPrincipalBoundary k K F.X F.π I₁ F.var F.idl F.reg hI₁ hOff₁).2.2.2.2.2.2
  refine ⟨J, ⟨hJ, FunctionFieldModels.ValuationCenters.isHomogeneousIdeal_of_rank_zero F.G hJ, ?_⟩, ?_, ?_⟩
  · intro R hR
    rw [FunctionFieldModels.ValuationCenters.pullback_eq_of_mem F.var F.idl hR]
    exact MinorsIdealIsStable.isCosupportedIn_of_one_mem hB hV F.var hJ F.idl hJoff R hR
  · intro R hR
    rw [heq] at hR
    obtain ⟨hl, R₁, hR₁, hd⟩ := NormalizedBlowupComposition.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
    have e := hBlowupBoundary R hl ⟨R₁, hR₁, hd⟩
    have hg := hgood₂ R hR
    unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogRegular at hg ⊢
    rw [e] at hg
    exact hg
  · intro R hR hsnc
    rw [heq]
    exact hG ⟨hR, hsnc⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
