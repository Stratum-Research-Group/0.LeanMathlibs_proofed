import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConnectedSpectrumRelativeClosureSingleton
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
open Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower

theorem connectedTensorSpectrum_of_connAtOfSimpleAlgebraic {p : ℕ} (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (hOne : ConnAtOfSimpleAlgebraic.{u} p) (hMax : ExistsMaximalImmediateExtension.{u}) : ConnectedTensorSpectrum.{u} p := by
  intro C N _ _ _ _ hC
  obtain ⟨S, _, _, _, _, f, hf⟩ := hAmb N
  letI nCS : NormedAlgebra C S :=
    { (f.comp (algebraMap C N)).toAlgebra with
      norm_smul_le := fun c s => by
        show ‖f (algebraMap C N c) * s‖ ≤ ‖c‖ * ‖s‖
        rw [norm_mul, hf, norm_algebraMap'] }
  let f' : N →ₐ[C] S := { f with commutes' := fun c => rfl }
  refine isConnected_tensorSpectrum_of_isometry hAm f' hf ?_
  exact isConnectedTensorSpectrum_ambient_of_hereditary hAm hCl (fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun C _ _ hC _ a => isConnectedTensorSpectrum_relativeAlgebraicClosure_singleton hOne hMax hAm hCl hAmb hC a) hC trivial

end Desingularization.SemistableReduction.AlgClosedValuedFields
