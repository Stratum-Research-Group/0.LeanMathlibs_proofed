import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LinearSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReducedFormOverField

theorem exists_linearized_polynomial {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    fieldGenerator k p := by
  intro K P _ _ _ _ _ η n n' j m T _ F A hA E Q hQ hQn
  exact frobenius_one T tateAlgebra_spec F A hA E Q hQ hQn

theorem exists_root_in_closedBall {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hX : fieldGenerator k p) (hP : ambientAlgebraPoint k p) : BallContainment k p := by
  intro K P _ _ _ _ _ v η hV _ _ n n' j m T F E Q _ hQ hQn
  let A : Subring P := (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure
  have hA : (A : Set P) = T.toReductionSetting.ambientAlgebra := rfl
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

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
