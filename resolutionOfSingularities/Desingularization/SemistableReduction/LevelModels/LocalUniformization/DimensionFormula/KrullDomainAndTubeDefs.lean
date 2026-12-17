import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
structure KrullDomainProperty : Prop where
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {x : K}, IsPoint R →
    (x ∈ R ↔ ∀ ξ ∈ spec R, IsRankOneValuation ξ → x ∈ ξ)
  fin : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {f : K}, IsAffineChart A → f ∈ A → f ≠ 0 →
    {ξ | ξ ∈ spec A ∧ IsRankOneValuation ξ ∧ ¬ IsUnitIn ξ f}.Finite
  minimal : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra vk.integer K} {f : K}, IsPoint R → f ∈ R → f ≠ 0 → ξ ∈ spec R →
    ¬ IsUnitIn ξ f → (IsRankOneValuation ξ ↔ ∀ ξ' ∈ spec ξ, ¬ IsUnitIn ξ' f → ξ' = ξ)
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {f : K}, IsPoint R → f ∈ nonunitsIn R → f ≠ 0 →
    ∃ ξ ∈ spec R, IsRankOneValuation ξ ∧ ¬ IsUnitIn ξ f
  val : ∀ {K : Type u} [Field K] [Algebra k K] {ξ : Subalgebra vk.integer K}, IsFractionSubalgebra ξ → IsRankOneValuation ξ → IsValuationSubalgebra ξ
def TubePointsSeparated : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} {w w' : SeminormPoint vk K},
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → w ∈ F.tube V → w' ∈ F.tube V → idealNorm F.X F.π w < 1 →
  (∀ J, IsCoherentIdealSheaf V J → IsCosupportedIn V J (pullback F.X F.π) → idealNorm V J w = idealNorm V J w') → w = w'
def CompactChartTubes : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K} {A},
  F.IsAdmissibleBlowup W → IsAffineChart A → spec A ⊆ W → @IsCompact _ F.normTopology (F.normalizedTube ∩ F.tube (spec A))
structure TubeTopology : Prop where
  cont : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K} {J}, F.IsAdmissibleBlowup W → IsCoherentIdealSheaf W J →
    @ContinuousOn _ _ F.normTopology _ (idealNorm W J) F.normalizedTube
  cont_open : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} {J}, F.IsAdmissibleBlowup W →
    IsOpenSubspace V W → IsCoherentIdealSheaf V J → @ContinuousOn _ _ F.normTopology _ (idealNorm V J) (F.normalizedTube ∩ F.tube V)
  cont_fun : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K} {A} {f : K}, F.IsAdmissibleBlowup W →
    IsAffineChart A → spec A ⊆ W → f ∈ A → @ContinuousOn _ _ F.normTopology _ (fun w => w.v f) (F.normalizedTube ∩ F.tube (spec A))
  compact : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K}, F.IsAdmissibleBlowup W → IsOpenSubspace V W →
    @IsCompact _ F.normTopology (F.normalizedTube ∩ F.tube V)
  lcompact : ValuationSpaceCompact vk
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
