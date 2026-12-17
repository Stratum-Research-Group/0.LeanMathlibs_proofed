import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.TensorSpectrumLift
import Desingularization.LogResolution.UniformizationStates.ClopenDiagonalNeighborhood
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness

open Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen Desingularization.NonarchimedeanAnalysis.LinearDisjointness in
theorem clopenNbhdDiagonalFinite_of_tensorSpectrumConnected {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hConn : TensorSpectrumConnectedOfBase.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) : ClopenNbhdDiagonalFinite.{u} p := by
  intro C N _ _ _ _ _ _ _ _ U honto hU hx0
  obtain ⟨Nh, _, _, _, _, j, hj⟩ := hAmb N
  have hB := isCompleteAlgClosedBase_topologicalClosureAlgebraicClosure (C := C) (j := j) p hj honto
  have hconn : IsConnected (tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh) := hConn (topologicalClosureAlgebraicClosure (C := C) j) Nh hB Nh
  have himg : separableDiagonalLocus C N = (fun y z => y (tensorProductMap j z)) '' tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := exists_mem_tensorSpectrum_comp_tensorProductMap_eq p hAmb hAm honto j hj x hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact comp_tensorProductMap_mem_separableDiagonalLocus j hj y hy
  have hpc : IsPreconnected (separableDiagonalLocus C N) := by
    rw [himg]
    exact (hconn.image _ (continuous_comp_tensorProductMap j).continuousOn).isPreconnected
  have hx0M : (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ separableDiagonalLocus C N := by
    refine ⟨⟨fun a b => by simp, fun a b => ?_, fun a b => by simp⟩, fun a _ => by simp⟩
    simp only [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  exact exists_finset_isSeparable_of_isClopen U hU _ hx0M hx0 hpc

end Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness
