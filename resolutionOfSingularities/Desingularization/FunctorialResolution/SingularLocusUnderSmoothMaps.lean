import Desingularization.FunctorialResolution.FunctorialBlowupTower.SingularLocusOfStages
import Desingularization.FunctorialResolution.RegularLocus
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

theorem singularLocus_eq_preimage_smooth {k : Type u} [Field k] {j : ℕ} {V W : Desingularization.Functorial.Variety k} (R : FunctorialBlowupTower k j) (a : SmoothMorphism W V)
    [PerfectField k] : R.singularImage W = a.f ⁻¹' R.singularImage V := by
  exact FunctorialBlowupTower.singularLocus_eq_preimage R regular_iff_regular_under_smooth a

end Desingularization.FunctorialResolution
