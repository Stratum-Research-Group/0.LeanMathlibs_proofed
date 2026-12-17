import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogSubmersiveChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] (hVar : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) :
    IsOpenIn X X := ⟨le_rfl, fun _ hR => hVar.pt hX hR⟩

theorem exists_center_of_mem_monomialCube (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hIdealSheafProperties : IdealSheafProperties k) (hVar : VarietyProperties k) (A : LocalizedFrame k) {K' : Type u} [Field K']
    [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ)
    (hv : IsCubeVariables i v N) {R' : Subalgebra k K'} (hR' : R' ∈ monomialCube i A.F.X A.F.π v N) :
    ∃ R ∈ A.F.X, ∃ g, A.F.π R = spanIn R {g} ∧ g ∈ R ∧ g ≠ 0 ∧ Dominates R' (R.map i) ∧
      R' ∈ spec (cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) ∧
      Dominates (R'.comap i) R ∧ pullbackIdeal i A.F.X A.F.π R' = spanIn R' {i g} := by
  obtain ⟨R, hR, hdom, hq, -, hloc, hdom2, hpull, hg, -⟩ :=
    hCen i ι v N A.F.X A.F.π hv A.F.var A.F.idl A.pp R' hR'
  obtain ⟨g, hgR⟩ := A.pp R hR
  obtain ⟨hqq, hva⟩ := hg g hgR
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self hVar A.F.var) A.F.idl hR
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
  · rw [hpull A.F.π, hgR, spanIn_image_spanIn i hdom.1, Set.image_singleton]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts
