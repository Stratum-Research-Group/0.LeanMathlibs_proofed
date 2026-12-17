import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LocalizedFrame
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsLocalization (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : ExistsLocalization k := by
  intro A J V hJ hV hne hinv
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hJCoherent : IsCoherentIdeal A.space J := hJ.1.1
  have hNv : IsNormalSeparatedVariety (normalizedBlowup A.space J) := (L.normalizedBlowup.var hXv hJCoherent).1
  have hVv : IsNormalSeparatedVariety V := L.var.openVar A.K V (normalizedBlowup A.space J) hNv hV hne
  have hMod : A.F.IsNormalizedBlowup (normalizedBlowup A.space J) := ⟨J, hJ.1, rfl⟩
  have hQ : A.F.IsAdmissibleIdeal V (pullback A.F.X A.F.π) :=
    L.model.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.space J) V A.F.π hMod hV (L.model.self A.F).2
  have hreg : ∀ R ∈ V, (1 : A.K) ∈ pullback A.F.X A.F.π R → IsLogRegular (pullback A.F.X A.F.π) R := by
    intro R hR h1
    have h2 := ((L.model.var hMod).2.2.2.2.2 R).1 ⟨hV.1 hR, h1⟩
    unfold IsLogRegular
    rw [L.idls.pull_self hXv A.F.idl h2.1]
    exact A.F.reg R h2.1 h2.2
  let F' := ExistsLocalization.localizedFrame A V hVv hinv hQ hreg
  obtain ⟨-, c'', -, hsame⟩ := FC.chainLifts A.c (W := A.space) (L.model.self A.F).1
    (ExistsLocalization.isOpenIn_self L.var hXv) A.F.inv J V hJ hV
  have hπ : ∀ R ∈ V, pullback F'.X F'.π R = pullback A.F.X A.F.π R := fun R hR =>
    L.idls.pull_self hVv hQ.1 hR
  refine ⟨F', ExistsLocalization.transport c'' rfl hπ, rfl, ⟨hJ, hV, rfl, fun _ _ => rfl, hsame⟩, ?_⟩
  intro R hR
  show IsPrincipalAt (pullback A.F.X A.F.π) R
  obtain ⟨R₀, hR₀, -, -, -, -, -, hsp, hd⟩ := hV.1 hR
  obtain ⟨g, hg⟩ := A.pp R₀ hR₀
  have hRl : BirationalSubalgebras.IsLocalSubalgebra R := ExistsLocalization.isLocalSubalgebra_of_mem L.base hVv hR
  refine ⟨g, ?_⟩
  rw [L.idls.pull_at hXv hR₀ hRl hd, hg, ExistsLocalization.spanIn_spanIn_singleton hd.1]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
