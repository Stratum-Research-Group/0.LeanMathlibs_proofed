import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.NonRegularLocusBlowup
open AlgebraicGeometry

universe u

namespace Desingularization.LogResolution.JacobianResolution.NonRegularLocusBlowup

theorem support_prod_subset {Y : Scheme.{u}} {ι : Type*} (s : Finset ι) (I : ι → Y.IdealSheafData) {Z : Set Y}
    (h : ∀ i ∈ s, ((I i).support : Set Y) ⊆ Z) : ((∏ i ∈ s, I i).support : Set Y) ⊆ Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.support_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul]
    rintro x (hx | hx)
    · exact h a (Finset.mem_insert_self _ _) hx
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hx

end Desingularization.LogResolution.JacobianResolution.NonRegularLocusBlowup
