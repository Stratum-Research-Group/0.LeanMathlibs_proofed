import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter NNReal
universe u

namespace UntiltPointSubalgebra
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

noncomputable def restrictToSubalgebra (w : LocalSeminorm Λ K) (A : Subalgebra Λ K) : A → ℝ≥0 := fun a => ⟨w.v a, w.nonneg a⟩

theorem restrictToSubalgebra_apply (w : LocalSeminorm Λ K) (A : Subalgebra Λ K) (a : A) : (restrictToSubalgebra w A a : ℝ) = w.v a := rfl

theorem isMulUltrametricSeminorm_restrictToSubalgebra (w : LocalSeminorm Λ K) (A : Subalgebra Λ K) (h1 : A ≤ w.R) : IsMulUltrametricSeminorm (restrictToSubalgebra w A) := by
  refine ⟨Subtype.ext (PointOfCenter.toFun_zero w), Subtype.ext w.one,
    fun x y => Subtype.ext (w.mul _ (h1 x.2) _ (h1 y.2)), fun x y => ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_max]
  exact w.add _ (h1 x.2) _ (h1 y.2)

theorem restrictToSubalgebra_le_one (w : LocalSeminorm Λ K) (A : Subalgebra Λ K) (hle : ∀ a ∈ A, w.v a ≤ 1) (x : A) : restrictToSubalgebra w A x ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  exact hle x x.2

end UntiltPointSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
