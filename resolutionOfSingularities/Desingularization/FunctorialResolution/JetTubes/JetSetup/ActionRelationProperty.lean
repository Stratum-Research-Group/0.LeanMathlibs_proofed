import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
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

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def ActionRelationSymmetric : Prop :=
  IsRepresentation S.ρ → ∀ (Λ : Type u) [CommRing Λ] [Algebra k Λ] (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] Λ) (g₀ : GL (Fin S.jetData.rank) Λ)
    (u v : Λˣ) (t₁ : Fin S.L → Λ) (tx : Fin S.jetData.rank → Λ),
    S.tValue ξ₂ = u * S.tValue ξ₁ →
    S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : Λ) * S.tValue ξ₁) ^ S.M • t₁ →
    S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) Λ) : Matrix _ _ Λ) + ((u : Λ) * S.tValue ξ₁) ^ S.M • tx →
    ∃ (g₀' : GL (Fin S.jetData.rank) Λ) (u' v' : Λˣ) (t₁' : Fin S.L → Λ) (tx' : Fin S.jetData.rank → Λ),
      S.tValue ξ₁ = u' * S.tValue ξ₂ ∧
      S.constantValues ξ₁ = (representationEval S.ρ g₀' u' v').mulVec (S.constantValues ξ₂) + ((u' : Λ) * S.tValue ξ₂) ^ S.M • t₁' ∧
      S.xValues ξ₁ = Matrix.vecMul (S.xValues ξ₂) ((g₀'⁻¹ : GL (Fin S.jetData.rank) Λ) : Matrix _ _ Λ) + ((u' : Λ) * S.tValue ξ₂) ^ S.M • tx'

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
