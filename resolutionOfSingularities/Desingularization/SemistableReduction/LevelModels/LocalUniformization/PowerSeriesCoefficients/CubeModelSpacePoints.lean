import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogSubmersiveChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] (hVar : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) :
    IsOpenSubspace X X := ⟨le_rfl, fun _ hR => hVar.pt hX hR⟩

theorem exists_point_below_of_mem_cubeModelSpace (hCen : CubePointLiesOverUniquePoint vk) (hIdealSheafProperties : IdealSheafProperties vk) (hVar : VarietyProperties vk) (A : LocalizedFrame vk) {K' : Type u} [Field K']
    [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ)
    (hv : IsCubeVariables i v N) {R' : Subalgebra vk.integer K'} (hR' : R' ∈ cubeModelSpace i A.F.X A.F.π v N) :
    ∃ R ∈ A.F.X, ∃ g, A.F.π R = span R {g} ∧ g ∈ R ∧ g ≠ 0 ∧ Dominates R' (R.map (i.restrictScalars vk.integer)) ∧
      R' ∈ spec (cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ CommutativeAlgebra.IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) ∧
      Dominates (R'.comap (i.restrictScalars vk.integer)) R ∧ pullbackIdeal i A.F.X A.F.π R' = span R' {i g} := by
  obtain ⟨R, hR, hdom, hq, -, hloc, hdom2, hpull, hg, -⟩ :=
    hCen i ι v N A.F.X A.F.π hv A.F.var A.F.idl A.pp R' hR'
  obtain ⟨g, hgR⟩ := A.pp R hR
  obtain ⟨hqq, hva⟩ := hg g hgR
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenSubspace_self hVar A.F.var) A.F.idl hR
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
  · rw [hpull A.F.π, hgR, span_image_span_of_map_le i hdom.1, Set.image_singleton]
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToCube
