import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SingleGenerator
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness

theorem fiber_isConnected {p : ℕ} (hAm : amalgamation.{u}) (hCl : algebraicClosure.{u}) (hAmb : ambientAlgebraicClosure.{u})
    (hOne : IsOneMinusConnected.{u} p) (hMax : MaximalImmediate.{u}) : FibersConnected.{u} p := by
  intro C N _ _ _ _ hC
  obtain ⟨S, _, _, _, _, f, hf⟩ := hAmb N
  letI nCS : NormedAlgebra C S :=
    { (f.comp (algebraMap C N)).toAlgebra with
      norm_smul_le := fun c s => by
        show ‖f (algebraMap C N c) * s‖ ≤ ‖c‖ * ‖s‖
        rw [norm_mul, hf, norm_algebraMap'] }
  let f' : N →ₐ[C] S := { f with commutes' := fun c => rfl }
  refine isConnectedAt_of_le hAm f' hf ?_
  exact isConnectedAt_ambient hAm hCl (fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun C _ _ hC _ a => isGenerated_one hOne hMax hAm hCl hAmb hC a) hC trivial

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
