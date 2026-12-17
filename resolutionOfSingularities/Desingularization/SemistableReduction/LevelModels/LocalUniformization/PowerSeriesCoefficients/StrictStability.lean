import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StrictStabilityPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isStrictlyStable_iff (hT : TorusPresentationProperties vk) (hI : IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.StrictlyStabilizesIdeal W J) :=
  isStrictlyStable_iff_isStable_and_forall_family hT hI

theorem isStrictlyStable_integralClosureIdeal_of_isStable (hT : TorusPresentationProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hId : IdealSheafProperties vk) (hI : IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) ∧ ∀ R ∈ W, ∀ p, IsMember c R p → MapsCoeffsInto p.τ (radicalIdeal J R) :=
  integralClosureIdeal_radicalIdeal_of_isStable hT hB hV hK hId hI

theorem isStable_idealAdd_idealMul_idealPow (hK : CoeffPreservationProperties vk) (hId : IdealSheafProperties vk) (hI : IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W I J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (idealAdd I J) ∧ IsStable c W (idealMul I J) ∧ ∀ n, IsStable c W (idealPow I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (idealAdd I J) ∧ IsStrictlyStable c W (idealMul I J) ∧ ∀ n, IsStrictlyStable c W (idealPow I n)) :=
  isStable_and_isStrictlyStable_idealAdd_idealMul_idealPow hK hId hI

theorem isStable_pullback (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hId : IdealSheafProperties vk) (hI : IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (pullback V J)) :=
  isStable_and_isStrictlyStable_pullback hB hV hK hId hI

theorem isStrictlyStable_extendFrom (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hCh : ChainProperties vk) (hCG : ExtendByClosureProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {V' J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsSeparatedVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' J) :=
  isStrictlyStable_extendFrom_of_isSeparatedVariety hB hV hCh hCG

theorem isMember_of_le (hB : SpecLocalizationProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R R' p}, IsSeparatedVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p :=
  isMember_of_le_of_isLocalSubalgebra hB

theorem isStrictlyStable_of_isMonomialIdeal (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hM : ModelProperties vk) (hCh : ChainProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ V₁ J, IsOpenSubspace V₁ V → IsCoherentIdealSheaf V₁ J → (∀ R ∈ V₁, IsMonomialIdeal (pullback F.X F.π) J R) → IsStrictlyStable c V₁ J :=
  isStrictlyStable_of_forall_isMonomialIdeal_pullback hV hK hM hCh

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdeals
