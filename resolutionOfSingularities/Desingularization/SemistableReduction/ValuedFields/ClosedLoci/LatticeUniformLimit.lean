import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussPointFiniteness
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UltraproductField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UnitDeterminant
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem uniformLimit_exists : UniformLimit.{u} := by
  intro ι H _ _ U
  exact ⟨UltraproductField.completedField H U, inferInstance, inferInstance, UltraproductField.integerRing H, UltraproductField.uniformizer H U,
    UltraproductField.projection_surjective H U, fun x => Iff.rfl, fun x => UltraproductField.tendsto_projection U x⟩

theorem latticeLimit_exists : LatticeInfimum.{u} := by
  intro j P _ _ hP A B c hc hAB hrec hdet
  have h : UltraproductField.LatticeData A B c :=
    ⟨hc, fun n a b => (hAB n a b).1, fun n a b => (hAB n a b).2, hrec, hdet⟩
  exact h.exists_isUnit_det hP.sph hP.onto

end Desingularization.SemistableReduction.RegularModels.HullDynamics
