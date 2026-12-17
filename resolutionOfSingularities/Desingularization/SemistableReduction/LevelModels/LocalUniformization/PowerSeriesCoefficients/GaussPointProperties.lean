import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointPresentationInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointSeparation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem GaussPointDescent.forall_isGenericTranslate_normalizedBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk) (hM : ModelProperties vk)
    (hN : NormalizedBlowupProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ J, IsStable c V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ z ∈ normalizedBlowup V J, ∀ ξ ∈ normalizedBlowup V J, w.HasCenter z → η.HasCenter ξ → ∀ l, c.IsPresentationWordAt z l →
      (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) ∧ IsGenericTranslate (expansionOfList l).τ z ξ := by
  intro K _ _ j F V W c hW ho hI w hw η hg J hJ _ z hz ξ hξ hwz hηξ l hl
  exact GaussPointDescent.isGenericTranslate_of_mem_normalizedBlowup hB hV hA hG hC hP hM hN c hW ho hI hw hg hJ hz hξ hwz hηξ hl

theorem GaussPointDescent.forall_isGaussPoint_properties_descend (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk)
    (hM : ModelProperties vk) (hId : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hKp : CoeffPreservationProperties vk) (hKr : KrullDomainProperty vk) (hS : StabilityProperties vk)
    (hGD : GoodnessDescendsFromGenericTranslate vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ → ξ ∈ spec z ∧
    (HasLogCoordinates (pullback F.X F.π) ξ → HasLogCoordinates (pullback F.X F.π) z) ∧ (IsSemistableAt (pullback F.X F.π) ξ → IsSemistableAt (pullback F.X F.π) z) ∧
    (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ monomials (pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧ ∀ J, IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  intro K _ _ j F V W c hW ho hI w _ η hg z hz ξ hξ hwz hηξ
  exact GaussPointDescent.properties_descend_of_isGaussPoint hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD c hW ho hI hg hz hξ hwz hηξ

theorem GaussPointDescent.forall_isGaussPoint_iff_of_samePresentations (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk)
    (hM : ModelProperties vk) (hId : IdealSheafProperties vk) (hT : TorusPresentationProperties vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} {F' : EquivariantVarietyWithBoundary vk K j} {V' : ModelSpace vk K} (c : PresentationChain F V) (c' : PresentationChain F' V'), F.IsAdmissibleBlowup W →
    IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → IsSeparatedVariety V' → IsOver V' V → IsEquivariant c V' → F'.G = F.G → SamePresentations c c' →
    (∀ R ∈ V', (1 : K) ∈ pullback F.X F.π R → R ∈ V) → ∀ w ∈ F.tube V', ∀ η, c'.IsGaussPoint w η ↔ c.IsGaussPoint w η := by
  intro K _ _ j F V W F' V' c c' hW ho hI hV' hov hE hG' hs hu w hw η
  exact GaussPointDescent.isGaussPoint_iff_of_samePresentations hB hV hA hG hC hP hM hId hT hExistsUniqueGaussPoint c c' hW ho hI hV' hov hE hG' hs hu hw η

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
