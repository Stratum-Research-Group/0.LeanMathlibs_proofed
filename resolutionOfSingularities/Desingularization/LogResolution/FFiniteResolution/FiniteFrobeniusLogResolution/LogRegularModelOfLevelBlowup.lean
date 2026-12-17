import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelProperties
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.NormalizedBlowupComp
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryNormalizedBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
universe u

theorem existsLogRegularModelContaining_of_levelBlowupProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ) (hL : LevelBlowupProperties k) (hL2 : LogRegularModelOfPrincipalLevelIdeal k n) :
    ExistsLogRegularModelContaining k n := by
  intro K _ _ X π σ G N htr hS hσ hσp hOff hgood hN hGX hGN
  obtain ⟨hl, hlo, hS', hσ', hσp', hOff', hgood', hGX', hGN', hpr'⟩ :=
    hL K X π σ G N hS hσ hσp hOff hgood hN hGX hGN
  obtain ⟨I', hI', hI'o, hI'g, hGI'⟩ :=
    hL2 K (normalizedBlowup X (addIdeal (powIdeal σ (2 * N)) π)) (pullback X π) (pullback X σ) G N htr hS' hσ' hσp' hOff' hgood' hN hGX'
      hGN' hpr'
  obtain ⟨J'', hJ'', hJ''o, hJ''e⟩ :=
    Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.normalizedBlowupCompIsNormalizedBlowup k K X π (addIdeal (powIdeal σ (2 * N)) π) I' hS.var hS.idl hl hlo hI' hI'o
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  have hup := Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.normalizedBlowupPreservesPrincipalBoundary k K X π (addIdeal (powIdeal σ (2 * N)) π) hS.var hS.idl hS.good hl hlo
  refine ⟨J'', hJ'', hJ''o, ?_, ?_⟩
  · intro R hR
    rw [hJ''e] at hR
    have hgR := hI'g R hR
    obtain ⟨hloc, R₁, hR₁, hd⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.NormalizedBlowupComposition.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
    have he := hup.2.2.2.2.2.2 R hloc ⟨R₁, hR₁, hd⟩
    unfold IsLogRegular at hgR ⊢
    rw [he] at hgR
    exact hgR
  · rw [hJ''e]
    exact hGI'

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
