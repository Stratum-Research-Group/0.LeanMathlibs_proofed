import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointsOfSameFamilies
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointSeparation
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem GaussPointCenters.gaussNorm_eq_and_isGenericTranslate_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    (hN : NormalizedBlowupProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ J, IsStable c V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ z ∈ normalizedBlowup V J, ∀ ξ ∈ normalizedBlowup V J, w.HasCenterOn z → η.HasCenterOn ξ → ∀ l, c.IsPresentationWordAt z l →
      (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ := by
  intro K _ _ j F V W c hW ho hI w hw η hg J hJ _ z hz ξ hξ hwz hηξ l hl
  exact GaussPointCenters.isGenericTranslate_of_mem_normalizedBlowup hB hV hA hG hC hP hM hN c hW ho hI hw hg hJ hz hξ hwz hηξ hl

theorem GaussPointCenters.mem_spec_and_ascends_of_isGaussPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hKp : PreservationProperties k) (hKr : KrullProperty k) (hS : StabilityProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenterOn z → η.HasCenterOn ξ → ξ ∈ spec z ∧
    (IsLogRegular (pullback F.X F.π) ξ → IsLogRegular (pullback F.X F.π) z) ∧ (IsSimpleNormalCrossingsAt (pullback F.X F.π) ξ → IsSimpleNormalCrossingsAt (pullback F.X F.π) z) ∧
    (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ monomials (pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧ ∀ J, IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  intro K _ _ j F V W c hW ho hI w _ η hg z hz ξ hξ hwz hηξ
  exact GaussPointCenters.center_properties_descend_of_isGaussPoint hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD c hW ho hI hg hz hξ hwz hηξ

theorem GaussPointCenters.isGaussPoint_iff_of_sameFamiliesAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hT : TorusPresentationProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} {F' : TorusVarietyWithBoundary k K j} {V' : BirationalSpace k K} (c : PresentationChain F V) (c' : PresentationChain F' V'), F.IsNormalizedBlowup W →
    IsOpenIn V W → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety V' → LiesOver V' V → IsEquivariant c V' → F'.G = F.G → SameFamiliesAt c c' →
    (∀ R ∈ V', (1 : K) ∈ pullback F.X F.π R → R ∈ V) → ∀ w ∈ F.tube V', ∀ η, c'.IsGaussPoint w η ↔ c.IsGaussPoint w η := by
  intro K _ _ j F V W F' V' c c' hW ho hI hV' hov hE hG' hs hu w hw η
  exact GaussPointCenters.isGaussPoint_iff_of_sameFamiliesAt_of_mem_tube hB hV hA hG hC hP hM hId hT hGaussPointExistsUnique c c' hW ho hI hV' hov hE hG' hs hu hw η

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
