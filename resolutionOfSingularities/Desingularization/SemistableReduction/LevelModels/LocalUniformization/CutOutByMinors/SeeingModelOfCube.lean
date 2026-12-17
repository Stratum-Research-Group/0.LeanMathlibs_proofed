import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CubeLastLayer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfCube
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex variableBound)
universe u

theorem existsSeeingModelOfCube {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk)
    (hS : CubeTowers.ExistsCubeSystem vk) (h2 : CubeTowers.PatchingAlongSliceForAllFrames vk) (h5 : CubeTowers.ExistsNearbyBoundingIdealOfRankOfCodim vk) : ExistsSeeingModelOfCube vk := by
  intro A m hcod hsm w hw J hJ hout
  obtain ⟨Y, e⟩ := hS A
  subst e
  obtain ⟨s, N, c, hN, hc, hW⟩ := hout
  have hPS : (toPointwiseModelSystem L Fm C Y).SlicingProperty := patchingAlongSlice L Fm C Y h2
  have hSt : (toPointwiseModelSystem L Fm C Y).RefinesOnHighRankLocus := toPointwiseModelSystem_refinesOnHighRankLocus L Fm C Y h5 m hcod (frame_extendsEquivalenceOnSmallerFrames Fm Y hsm)
  have hsub : (∅ : Finset VariableIndex) ⊆ ∅ ∪ lastLayerVariables s N := Finset.empty_subset _
  have hcube : IsCube (Y.A ∅) (Y.A (∅ ∪ lastLayerVariables s N)) (Y.i hsub)
      (fun a : ↥((∅ ∪ lastLayerVariables s N) \ ∅) => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun _ => N) :=
    variableBoundExponent_eq_const hN ▸ Y.cube hsub
  obtain ⟨W, hWs, hWsee⟩ := hW (Y.A (∅ ∪ lastLayerVariables s N)) (Y.i hsub) _ _ (cubeVariableEquiv s N) hcube
  let J₀ : (toPointwiseModelSystem L Fm C Y).LogFunctionIndex ∅ := (⟨(J, 1), hJ, one_pos⟩ : StableRationalIdeal (Y.A ∅))
  let wL : (toPointwiseModelSystem L Fm C Y).L ∅ := NormalizedTubeSpace.mk w hw
  have hcc : ∀ u ∈ lastLayerVariables s N, -variableBound u < logRadii s c u ∧ logRadii s c u < 0 := by
    intro u hu
    rw [variableBound_of_mem_lastLayerVariables hN hu]
    obtain ⟨a, rfl⟩ := mem_lastLayerVariables_iff.1 hu
    rw [logRadii_inr]
    have h0 : 0 < c a := (Real.exp_pos _).trans (hc a).1
    refine ⟨?_, Real.log_neg h0 (hc a).2⟩
    have := Real.log_lt_log (Real.exp_pos _) (hc a).1
    rwa [Real.log_exp] at this
  have hind : LinearIndependent ℚ fun _ : Fin 1 => (toPointwiseModelSystem L Fm C Y).lg ((toPointwiseModelSystem L Fm C Y).pi ∅) wL :=
    linearIndependent_unique_iff.2 (by rw [(toPointwiseModelSystem L Fm C Y).lg_pi]; norm_num)
  have hAw : ∀ z ∈ ValuationSpaceFamilies.PointwiseModelSystem.valueFiber wL, ValuationSpaceFamilies.PointwiseModelSystem.toBase z ∈ ValuationSpaceFamilies.PointwiseModelSystem.valueFiber wL := fun z hz => by
    unfold ValuationSpaceFamilies.PointwiseModelSystem.toBase; rwa [(toPointwiseModelSystem L Fm C Y).pr_refl]
  have hZ0 : ∀ z : (toPointwiseModelSystem L Fm C Y).L (∅ ∪ lastLayerVariables s N), (toPointwiseModelSystem L Fm C Y).pr Finset.subset_union_left z ∈ ValuationSpaceFamilies.PointwiseModelSystem.valueFiber wL →
      (∀ u ∈ lastLayerVariables s N, ∀ hu, (toPointwiseModelSystem L Fm C Y).lg ((toPointwiseModelSystem L Fm C Y).mu u hu) z = logRadii s c u) →
      z ∈ (toPointwiseModelSystem L Fm C Y).PS (⟨W, hWs⟩ : StableModel (Y.A (∅ ∪ lastLayerVariables s N))) ((toPointwiseModelSystem L Fm C Y).pull (Finset.empty_subset _) J₀) := by
    intro z hz hu
    obtain ⟨-, w', hw', hr⟩ := liesOverClass_of_toBase_mem_valueFiber L Fm C Y wL z hz
    refine hWsee z.1 z.2 w' hw' hr fun a => ?_
    have h1 := hu _ (mem_lastLayerVariables_iff.2 ⟨a, rfl⟩) (Finset.mem_union_right _ (mem_lastLayerVariables_iff.2 ⟨a, rfl⟩))
    have h0 : 0 < c a := (Real.exp_pos _).trans (hc a).1
    rw [logRadii_inr] at h1
    have h3 : Real.log (z.1.v (Y.μ _ (Finset.mem_union_right _ (mem_lastLayerVariables_iff.2 ⟨a, rfl⟩)))) = Real.log (c a) :=
      (logNorm_variableRationalIdeal L Fm C Y _ _ z).symm.trans h1
    exact eq_of_log_eq_of_lt_one (z.1.nonneg _) h0 (hc a).2 h3
  obtain ⟨Z', hZ', -⟩ := ValuationSpaceFamilies.PointwiseModelSystem.CubeBoxGeometry.exists_model_of_slice_of_linearIndependent (G := toPointwiseModelSystem L Fm C Y) (R := ∅) (U := lastLayerVariables s N) hPS hSt
    (fun _ _ h => absurd h (Finset.notMem_empty _)) (logRadii s c) hcc J₀ wL 0 le_rfl
    (fun _ => (toPointwiseModelSystem L Fm C Y).pi ∅) (fun _ => ValuationSpaceFamilies.PointwiseModelSystem.CubeBoxGeometry.dom_pi) hind (trivialModel C) (⟨W, hWs⟩ : StableModel (Y.A (∅ ∪ lastLayerVariables s N)))
    (A := ValuationSpaceFamilies.PointwiseModelSystem.valueFiber wL) (Bd := ∅) (O := ∅) (ValuationSpaceFamilies.PointwiseModelSystem.CubeBoxGeometry.isClosed_levelClass wL) isClosed_empty isOpen_empty
    subset_rfl (Set.empty_subset _) hAw (Set.empty_subset _) hZ0 (fun z hz => absurd hz (Set.notMem_empty _))
  refine ⟨Z'.1, Z'.2, fun w' hw' => ?_⟩
  have hin : NormalizedTubeSpace.mk w' hw'.1 ∈ ValuationSpaceFamilies.PointwiseModelSystem.valueFiber wL := fun Q => by
    show Real.log ((Y.A ∅).idealNorm Q.1.1 w') / _ = Real.log ((Y.A ∅).idealNorm Q.1.1 w) / _
    rw [hw'.2 Q.1.1 Q.2.1]
  refine hasNormalizedTubeNeighborhood_of_mem_interior _ _ (fun u hu => ?_) (NormalizedTubeSpace.mk w' hw'.1) (hZ' hin)
  have := ValuationSpaceFamilies.PointwiseModelSystem.CubeBoxGeometry.mem_seeingLocus_congr (G := toPointwiseModelSystem L Fm C Y) (J' := J₀)
    (fun y => by rw [(toPointwiseModelSystem L Fm C Y).lg_pull, (toPointwiseModelSystem L Fm C Y).pr_refl]) hu
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
