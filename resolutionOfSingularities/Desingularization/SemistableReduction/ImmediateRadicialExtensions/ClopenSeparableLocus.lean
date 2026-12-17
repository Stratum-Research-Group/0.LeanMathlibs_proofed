import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumLifting
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableLocus
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus

open Desingularization.SemistableReduction.AlgClosedValuedFields.ClopenTensorSpectrum Desingularization.NonarchimedeanAnalysis.LinearDisjointness in
theorem clopenContainsSeparableLocus_of_connected {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hConn : ConnectedTensorSpectrum.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) : ClopenContainsSeparableLocus.{u} p := by
  intro C N _ _ _ _ _ _ _ _ U honto hU hx0
  obtain ⟨Nh, _, _, _, _, j, hj⟩ := hAmb N
  have hB := isCompleteAlgClosedBase_algClosureTopologicalClosure (C := C) (j := j) p hj honto
  have hconn : IsConnected (tensorSpectrum (algClosureTopologicalClosure (C := C) j) Nh Nh) := hConn (algClosureTopologicalClosure (C := C) j) Nh hB Nh
  have himg : separableDiagonalPoints C N = (fun y z => y (tensorProductMap j z)) '' tensorSpectrum (algClosureTopologicalClosure (C := C) j) Nh Nh := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := exists_mem_tensorSpectrum_comp_tensorProductMap_eq p hAmb hAm honto j hj x hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact comp_tensorProductMap_mem_separableDiagonalPoints j hj y hy
  have hpc : IsPreconnected (separableDiagonalPoints C N) := by
    rw [himg]
    exact (hconn.image _ (continuous_comp_tensorProductMap j).continuousOn).isPreconnected
  have hx0M : (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ separableDiagonalPoints C N := by
    refine ⟨⟨fun a b => by simp, fun a b => ?_, fun a b => by simp⟩, fun a _ => by simp⟩
    simp only [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  exact exists_separable_finset_of_isClopen U hU _ hx0M hx0 hpc

end Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus
