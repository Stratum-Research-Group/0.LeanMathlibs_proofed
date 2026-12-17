import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphism
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

section
variable [QuasiSeparatedSpace S] {U : S.Opens} (hne : genericPoint S ∈ U)

theorem fromSpecFunctionField_closedPoint : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) = genericPoint S :=
  Scheme.fromSpecStalk_closedPoint

theorem fromSpecFunctionField_closedPoint_mem (hne : genericPoint S ∈ U) : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) ∈ U := by
  rw [fromSpecFunctionField_closedPoint]
  exact hne

noncomputable def sectionsPreimageIsoFunctionField : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≅ S.functionField :=
  (Spec S.functionField).presheaf.mapIso
    (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem (fromSpecFunctionField S) (fromSpecFunctionField_closedPoint_mem hne)).symm).op ≪≫ Scheme.ΓSpecIso _

noncomputable def sectionsPreimageEquivField : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃+* K :=
  (sectionsPreimageIsoFunctionField hne).commRingCatIsoToRingEquiv.trans (RingEquiv.ofBijective M.φ M.bij)

theorem sectionsPreimageEquivField_apply (w : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) : sectionsPreimageEquivField M hne w = M.φ ((sectionsPreimageIsoFunctionField hne).hom.hom w) := rfl

end

end Desingularization.SemistableReduction.SchemeModels.Normalization
