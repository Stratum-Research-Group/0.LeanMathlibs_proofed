import Desingularization.SemistableReduction.CubeCharts.CubeGaussPoints
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CubeReindex
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.exists_isGaussPoint_of_mem_tube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (w : A.Point) (hw : w ∈ A.F.tube A.space) :
    ∃ η, A.c.IsGaussPoint w η :=
  (hGaussPointUnique A.K A.j A.F A.F.X A.F.X A.c (hL.resolutionHypotheses_of_logRegularChartProperties.sm A.K A.j A.F) (isOpenSubspace_self A.F) A.F.inv w hw).1.exists

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.mem_link_and_isGaussPoint_of_isGaussPoint (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hGaussPointSeparation : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointSeparation k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    (w : A.Point) (hw : w ∈ A.F.link) (η : A.Point) (hη : A.c.IsGaussPoint w η) :
    η ∈ A.F.link ∧ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A η ∧ η ∈ A.levelSet w ∧ ∀ w' ∈ A.levelSet w, A.c.IsGaussPoint w' η := by
  have hm : A.F.IsNormalizedBlowupModel A.F.X := hL.resolutionHypotheses_of_logRegularChartProperties.sm A.K A.j A.F
  have hop := isOpenSubspace_self A.F
  have t27 := (hGaussPointUnique A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w hw.1).2 η hη
  have hηL : η ∈ A.F.link := ⟨t27.1, t27.2.1.trans hw.2⟩
  have ginv := (hFC.gaussPointProperties.inv A.c hm hop A.F.inv w hw.1 η hη).2.1
  have t28 := (hGaussPointSeparation A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w ⟨hw, hw.1⟩ η hη).1
  refine ⟨hηL, ⟨t27.1, ginv⟩, ⟨hηL, fun J hJ => (t28 η ⟨hηL, t27.1⟩).1 ginv J hJ⟩, fun w' hw' => ?_⟩
  exact (t28 w' ⟨hw'.1, hw'.1.1⟩).2 hw'.2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_empty_cubeVariables (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) (i : ℕ) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube (Y.A ∅) (Y.A (Desingularization.Patching.cubeVariables i)) (Y.i (Finset.empty_subset _))
    (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.μ b.1 b.2) (fun _ => 1) :=
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.AdjoinedVariables.isCube_incl_of_bijOn_sdiff Y (Finset.empty_subset _) Subtype.val (fun b => b.2) (fun b => Finset.notMem_empty _)
    Subtype.val_injective (fun y hy _ => ⟨⟨y, hy⟩, rfl⟩) _ _ (fun _ => rfl)
    (fun b => by obtain ⟨l, hl⟩ := exists_inl_of_mem_cubeVariables i b.1 b.2; rw [hl]; rfl)

end Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
