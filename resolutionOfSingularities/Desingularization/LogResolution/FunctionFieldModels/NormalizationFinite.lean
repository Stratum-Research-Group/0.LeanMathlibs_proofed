import Desingularization.LogResolution.FunctionFieldModels.SchemeNormalization
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LocalPrincipalization.NormalizedBlowupOfVariety
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels.Normalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

section
variable [QuasiSeparatedSpace S] {U : S.Opens} (hne : genericPoint S ∈ U)

theorem fromSpecFunctionField_closedPoint : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) = genericPoint S :=
  Scheme.fromSpecStalk_closedPoint

theorem fromSpecFunctionField_closedPoint_mem (hne : genericPoint S ∈ U) : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) ∈ U := by
  rw [fromSpecFunctionField_closedPoint]
  exact hne

noncomputable def sectionsPreimageIso : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≅ S.functionField :=
  (Spec S.functionField).presheaf.mapIso
    (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem (fromSpecFunctionField S) (fromSpecFunctionField_closedPoint_mem hne)).symm).op ≪≫ Scheme.ΓSpecIso _

noncomputable def sectionsPreimageRingEquiv : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃+* K :=
  (sectionsPreimageIso hne).commRingCatIsoToRingEquiv.trans (RingEquiv.ofBijective M.φ M.bij)

theorem sectionsPreimageRingEquiv_apply (w : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) : sectionsPreimageRingEquiv M hne w = M.φ ((sectionsPreimageIso hne).hom.hom w) := rfl

end

end Desingularization.LogResolution.SchemeModels.Normalization
