import Desingularization.FunctorialResolution.JetTubes.JetSetup.ActionRelationProperty
import Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.GroupPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace InverseRelation

theorem inv_mul_eq_of_eq_mul {Λ : Type u} [CommRing Λ] (u : Λˣ) {a b : Λ} (h : b = (u : Λ) * a) :
    ((u⁻¹ : Λˣ) : Λ) * b = a := by
  rw [h, ← mul_assoc, Units.inv_mul, one_mul]

end InverseRelation

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

theorem action_relation_symmetric (S : JetSetup k A K Q q m) : S.ActionRelationSymmetric := by
  intro hρ Λ _ _ ξ₁ ξ₂ g₀ u v t₁ tx ht hc hx
  obtain ⟨hmul, hone, -⟩ := hρ Λ
  have hinv : representationEval S.ρ g₀⁻¹ u⁻¹ v⁻¹ * representationEval S.ρ g₀ u v = 1 := by
    rw [← hmul, inv_mul_cancel, inv_mul_cancel, inv_mul_cancel, hone, Units.val_one, one_smul]
  have ht' : ((u⁻¹ : Λˣ) : Λ) * S.tValue ξ₂ = S.tValue ξ₁ :=
    InverseRelation.inv_mul_eq_of_eq_mul u ht
  refine ⟨g₀⁻¹, u⁻¹, v⁻¹,
    -((u : Λ) ^ S.M) • (representationEval S.ρ g₀⁻¹ u⁻¹ v⁻¹).mulVec t₁,
    -((u : Λ) ^ S.M) • Matrix.vecMul tx (g₀ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ),
    ht'.symm, ?_, ?_⟩
  · rw [ht', hc, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
      Matrix.mulVec_smul, mul_pow]
    module
  · rw [ht', hx, inv_inv, Matrix.add_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.vecMul_one, Matrix.smul_vecMul, mul_pow]
    module

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
