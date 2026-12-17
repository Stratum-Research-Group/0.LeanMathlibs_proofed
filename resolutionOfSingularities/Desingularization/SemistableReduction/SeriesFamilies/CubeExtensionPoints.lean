import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersiveChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeChainLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] (hVar : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) :
    Desingularization.LogRegularModels.IsOpenSubspace X X := ⟨le_rfl, fun _ hR => hVar.pt hX hR⟩

theorem exists_dominated_point_of_mem_cubeExtensionSpace (hCen : CubePointLiesOverUniquePoint k) (hCoherentIdealProperties : CoherentIdealProperties k) (hVar : NormalVarietyProperties k) (A : LocalizedFrame k) {K' : Type u} [Field K']
    [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ)
    (hv : IsCubeVariables i v N) {R' : Subalgebra k K'} (hR' : R' ∈ cubeExtensionSpace i A.F.X A.F.π v N) :
    ∃ R ∈ A.F.X, ∃ g, A.F.π R = Desingularization.LogRegularModels.spanIn R {g} ∧ g ∈ R ∧ g ≠ 0 ∧ Desingularization.LogRegularModels.Dominates R' (R.map i) ∧
      R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ BirationalAlgebra.IsLocalSubalgebra (R'.comap i) ∧
      Desingularization.LogRegularModels.Dominates (R'.comap i) R ∧ pullAlong i A.F.X A.F.π R' = Desingularization.LogRegularModels.spanIn R' {i g} := by
  obtain ⟨R, hR, hdom, hq, -, hloc, hdom2, hpull, hg, -⟩ :=
    hCen i ι v N A.F.X A.F.π hv A.F.var A.F.idl A.pp R' hR'
  obtain ⟨g, hgR⟩ := A.pp R hR
  obtain ⟨hqq, hva⟩ := hg g hgR
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hCoherentIdealProperties.at_pt (isOpenIn_self hVar A.F.var) A.F.idl hR
  refine ⟨R, hR, g, hgR, ?_, ?_, hdom, hqq ▸ hq, fun a => (hva a).1, hloc, hdom2, ?_⟩
  · apply hsub
    rw [hgR]
    exact Submodule.subset_span rfl
  · rintro rfl
    have hf : f ∈ A.F.π R := by
      rw [hT]; exact Submodule.subset_span hfT
    rw [hgR] at hf
    change f ∈ Submodule.span R {(0 : A.K)} at hf
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at hf
    exact hf0 hf
  · rw [hpull A.F.π, hgR, span_image_span i hdom.1, Set.image_singleton]
end Desingularization.SemistableReduction.BallFamilies.CubeChainLifts
