import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.HomogeneousSpan
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.ParameterWeight
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.IdealProducts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.ideal_finset_prod (X : Scheme.{u}) {n : ℕ} (I : Fin n → X.IdealSheafData) (U : X.affineOpens) :
    (∏ l, I l).ideal U = ∏ l, (I l).ideal U := by
  classical
  have key : ∀ s : Finset (Fin n), (∏ l ∈ s, I l).ideal U = ∏ l ∈ s, (I l).ideal U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Scheme.IdealSheafData.ideal_top]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Scheme.IdealSheafData.ideal_mul,
        Pi.mul_apply, ih]
  exact key Finset.univ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.IdealProducts
