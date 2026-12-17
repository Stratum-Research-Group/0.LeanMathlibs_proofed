import Desingularization.SemistableReduction.SncBlowups.CubeSystemModels
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.CubeVariables
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.Cubes.LogNorm Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube
open Desingularization.Patching (Variable logRadiusBound)
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsModelNearClassOfCube_of_existsCubeSystem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k)
    (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchOnSliceForAllFrames k) (h5 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRefinementOfSmallerCodim k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsModelNearClassOfCube k := by
  intro A m hcod hsm w hw J hJ hout
  obtain ⟨Y, e⟩ := hS A
  subst e
  obtain ⟨s, N, c, hN, hc, hW⟩ := hout
  have hPS : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).SliceGluingProperty := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.existsPatchOnSlice L Fm C Y h2
  have hSt : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).IndependentValuesInterior := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus_independentValuesInterior L Fm C Y h5 m hcod (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsModelNearClassOfCube.existsIdealSeeingOfSmaller_frame_of_empty Fm Y hsm)
  have hsub : (∅ : Finset Desingularization.Patching.Variable) ⊆ ∅ ∪ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N := Finset.empty_subset _
  have hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube (Y.A ∅) (Y.A (∅ ∪ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N)) (Y.i hsub)
      (fun a : ↥((∅ ∪ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N) \ ∅) => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun _ => N) :=
    varExponent_cubeVariables_eq hN ▸ Y.cube hsub
  obtain ⟨W, hWs, hWsee⟩ := hW (Y.A (∅ ∪ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N)) (Y.i hsub) _ _ (variableEquiv s N) hcube
  let J₀ : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).LogFunctionIndex ∅ := (⟨(J, 1), hJ, one_pos⟩ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A ∅))
  let wL : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).L ∅ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk w hw
  have hcc : ∀ u ∈ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N, -Desingularization.Patching.logRadiusBound u < logRadii s c u ∧ logRadii s c u < 0 := by
    intro u hu
    rw [logRadiusBound_eq_of_mem_cubeVariables hN hu]
    obtain ⟨a, rfl⟩ := mem_cubeVariables_iff.1 hu
    rw [logRadii_inr_eq_log]
    have h0 : 0 < c a := (Real.exp_pos _).trans (hc a).1
    refine ⟨?_, Real.log_neg h0 (hc a).2⟩
    have := Real.log_lt_log (Real.exp_pos _) (hc a).1
    rwa [Real.log_exp] at this
  have hind : LinearIndependent ℚ fun _ : Fin 1 => (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).pi ∅) wL :=
    linearIndependent_unique_iff.2 (by rw [(_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg_pi]; norm_num)
  have hAw : ∀ z ∈ Desingularization.Patching.PointwiseModelSystem.valueClass wL, Desingularization.Patching.PointwiseModelSystem.base z ∈ Desingularization.Patching.PointwiseModelSystem.valueClass wL := fun z hz => by
    unfold Desingularization.Patching.PointwiseModelSystem.base; rwa [(_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).pr_refl]
  have hZ0 : ∀ z : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).L (∅ ∪ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N), (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).pr Finset.subset_union_left z ∈ Desingularization.Patching.PointwiseModelSystem.valueClass wL →
      (∀ u ∈ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N, ∀ hu, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).mu u hu) z = logRadii s c u) →
      z ∈ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).PS (⟨W, hWs⟩ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.A (∅ ∪ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N))) ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).pull (Finset.empty_subset _) J₀) := by
    intro z hz hu
    obtain ⟨-, w', hw', hr⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.liesOverClass_of_base_mem_valueClass L Fm C Y wL z hz
    refine hWsee z.1 z.2 w' hw' hr fun a => ?_
    have h1 := hu _ (mem_cubeVariables_iff.2 ⟨a, rfl⟩) (Finset.mem_union_right _ (mem_cubeVariables_iff.2 ⟨a, rfl⟩))
    have h0 : 0 < c a := (Real.exp_pos _).trans (hc a).1
    rw [logRadii_inr_eq_log] at h1
    have h3 : Real.log (z.1.v (Y.μ _ (Finset.mem_union_right _ (mem_cubeVariables_iff.2 ⟨a, rfl⟩)))) = Real.log (c a) :=
      (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal L Fm C Y _ _ z).symm.trans h1
    exact eq_of_log_eq_log_of_lt_one (z.1.nonneg _) h0 (hc a).2 h3
  obtain ⟨Z', hZ', -⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_model_of_slice_of_linearIndependent_logAbs (G := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y) (R := ∅) (U := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N) hPS hSt
    (fun _ _ h => absurd h (Finset.notMem_empty _)) (logRadii s c) hcc J₀ wL 0 le_rfl
    (fun _ => (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).pi ∅) (fun _ => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_uniformizer) hind (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.trivialModel C) (⟨W, hWs⟩ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.A (∅ ∪ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N)))
    (A := Desingularization.Patching.PointwiseModelSystem.valueClass wL) (Bd := ∅) (O := ∅) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isClosed_levelClass wL) isClosed_empty isOpen_empty
    subset_rfl (Set.empty_subset _) hAw (Set.empty_subset _) hZ0 (fun z hz => absurd hz (Set.notMem_empty _))
  refine ⟨Z'.1, Z'.2, fun w' hw' => ?_⟩
  have hin : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk w' hw'.1 ∈ Desingularization.Patching.PointwiseModelSystem.valueClass wL := fun Q => by
    show Real.log ((Y.A ∅).idealNorm Q.1.1 w') / _ = Real.log ((Y.A ∅).idealNorm Q.1.1 w) / _
    rw [hw'.2 Q.1.1 Q.2.1]
  refine _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.hasNeighborhoodOnLink_of_mem_interior _ _ (fun u hu => ?_) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk w' hw'.1) (hZ' hin)
  exact Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (G := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y) (J' := J₀)
    (fun y => by rw [(_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg_pull, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).pr_refl]) hu

end Desingularization.SemistableReduction.SingularLocusIdeals
