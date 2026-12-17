import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.BoundedRingHomExtension
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames.AdjoinClosureBoundedHom

theorem existsBoundedExtensionOfUnitBallPoint {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsBoundedExtensionOfUnitBallPoint k p := by
  intro K P _ _ _ _ _ η n n' j m T _ F A hA E Q hQ hQn
  exact exists_bounded_ringHom_adjoinClosure T tateDivisionWithBounds F A hA E Q hQ hQn

theorem forallFrameBall {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hX : ExistsBoundedExtensionOfUnitBallPoint k p) (hP : BoundedPointIsConjugateHullPoint k p) : ForallFrameBall k p := by
  intro K P _ _ _ _ _ v η hV _ _ n n' j m T F E Q _ hQ hQn
  let A : Subring P := (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure
  have hA : (A : Set P) = T.toTangentSetting.adjoinClosure := rfl
  obtain ⟨χ, hχn, hχK, hχη⟩ := hX K P η n n' j m T hV.1 F A hA E Q hQ hQn
  obtain ⟨σ, hσ, z, hz, hres⟩ := hP K P η n n' j m T hV.1 A hA E χ hχn hχK
  refine ⟨σ, hσ, z, hz, fun h => ?_⟩
  have memA : η h ∈ A := by
    rw [← SetLike.mem_coe, hA]
    exact subset_closure (Subring.subset_closure (Or.inr ⟨h, rfl⟩))
  have key := hres ⟨η h, memA⟩ ⟨η h, T.L_le h⟩ rfl
  rw [hχη _ h rfl] at key
  rw [key]
  have hr : T.restriction ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := T.lift_L h
  rw [hr]

end Desingularization.SemistableReduction.AffinoidFrames
