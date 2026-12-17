import Desingularization.SemistableReduction.LocalDominatingModels.ExistenceOfLocalizations
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FrameTransport
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.existsLocalization (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k := by
  intro A J V hJ hV hne hinv
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hCoherent : Desingularization.LogRegularModels.IsCoherentIdeal A.space J := hJ.1.1
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space J) := (L.normalizedBlowupChartDescription.var hXv hCoherent).1
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := L.var.openVar A.K V (Desingularization.LogRegularModels.normalizedBlowup A.space J) hNv hV hne
  have hMod : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space J) := ⟨J, hJ.1, rfl⟩
  have hQ : A.F.IsAdmissibleIdeal V (Desingularization.LogRegularModels.pullback A.F.X A.F.π) :=
    L.model.pullbackIdealQuasiCoherent A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.space J) V A.F.π hMod hV (L.model.self A.F).2
  have hreg : ∀ R ∈ V, (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R := by
    intro R hR h1
    have h2 := ((L.model.var hMod).2.2.2.2.2 R).1 ⟨hV.1 hR, h1⟩
    unfold Desingularization.LogRegularModels.IsLogRegular
    rw [L.idls.pull_self hXv A.F.idl h2.1]
    exact A.F.reg R h2.1 h2.2
  let F' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization.localizedFrame A V hVv hinv hQ hreg
  obtain ⟨-, c'', -, hsame⟩ := FC.chainLifts A.c (W := A.space) (L.model.self A.F).1
    (ExistsLocalization.isOpenSubspace_self L.var hXv) A.F.inv J V hJ hV
  have hπ : ∀ R ∈ V, Desingularization.LogRegularModels.pullback F'.X F'.π R = Desingularization.LogRegularModels.pullback A.F.X A.F.π R := fun R hR =>
    L.idls.pull_self hVv hQ.1 hR
  refine ⟨F', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization.transport c'' rfl hπ, rfl, ⟨hJ, hV, rfl, fun _ _ => rfl, hsame⟩, ?_⟩
  intro R hR
  show IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R
  obtain ⟨R₀, hR₀, -, -, -, -, -, hsp, hd⟩ := hV.1 hR
  obtain ⟨g, hg⟩ := A.pp R₀ hR₀
  have hRl : BirationalAlgebra.IsLocalSubalgebra R := ExistsLocalization.isLocalSubalgebra_of_mem_isNormalVariety L.base hVv hR
  refine ⟨g, ?_⟩
  rw [L.idls.pull_at hXv hR₀ hRl hd, hg, ExistsLocalization.spanIn_spanIn_singleton hd.1]
end Desingularization.SemistableReduction.Cubes
