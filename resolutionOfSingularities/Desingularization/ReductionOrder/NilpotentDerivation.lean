import Desingularization.CompleteValuedFields.AffineLineFibrationDefs
import Desingularization.ReductionOrder.DerivationKernel

universe u

namespace Desingularization.NilpotentDerivations

theorem nilpotentDerivationHasSlice {p : ℕ} [Fact p.Prime] : NonarchimedeanAnalysis.NilpotentDerivationHasSlice.{u} p := by
  intro O _ _ _ σ _ _ v i hnil hu
  exact OrderFiltration.exists_kernel_eq_range_subst_of_iterate_eq_zero p v i hnil hu

end Desingularization.NilpotentDerivations
