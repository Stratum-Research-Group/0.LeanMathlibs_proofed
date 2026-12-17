import Desingularization.SemistableReduction.SeriesFamilies.UniqueGaussPointConsequences
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussPointEquivariance
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussPointSeparation
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace GaussCenters
theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussFormula_and_isGenericTranslate_on_normalizedBlowup (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k)
    (hN : NormalizedBlowupChartDescription k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} {W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ J, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J → Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) →
    ∀ z ∈ Desingularization.LogRegularModels.normalizedBlowup V J, ∀ ξ ∈ Desingularization.LogRegularModels.normalizedBlowup V J, w.HasCenter z → η.HasCenter ξ → ∀ l, c.IsPresentationWordAt z l →
      (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((composeList l).τ f)) ∧ IsGenericTranslate (composeList l).τ z ξ := by
  intro K _ _ j F V W c hW ho hI w hw η hg J hJ _ z hz ξ hξ hwz hηξ l hl
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussFormula_and_isGenericTranslate_of_mem_normalizedBlowup hB hV hA hG hC hP hM hN c hW ho hI hw hg hJ hz hξ hwz hηξ hl
end GaussCenters

namespace GaussCenters
theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.forall_gaussCenter_mem_spec_and_descends (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hKp : CoeffPreservationProperties k) (hKr : KrullProperty k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k)
    (hGD : GoodDescendsFromGenericTranslate k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} {W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ → ξ ∈ Desingularization.LogRegularModels.spec z ∧
    (Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) z) ∧ (Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) z) ∧
    (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) ξ, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z, Desingularization.LogRegularModels.IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧ ∀ J, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  intro K _ _ j F V W c hW ho hI w _ η hg z hz ξ hξ hwz hηξ
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussCenter_mem_spec_and_descends hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD c hW ho hI hg hz hξ hwz hηξ
end GaussCenters

namespace GaussCenters
theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isGaussPoint_iff_of_samePresentations (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hId : CoherentIdealProperties k) (hT : HasTorusPresentations k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} {W : Desingularization.LogRegularModels.Model k K} {F' : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V' : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' V'), F.IsNormalizedBlowupModel W →
    Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsNormalVariety V' → LiesOver V' V → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c V' → F'.G = F.G → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c' →
    (∀ R ∈ V', (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R → R ∈ V) → ∀ w ∈ F.tube V', ∀ η, c'.IsGaussPoint w η ↔ c.IsGaussPoint w η := by
  intro K _ _ j F V W F' V' c c' hW ho hI hV' hov hE hG' hs hu w hw η
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isGaussPoint_iff_of_samePresentations_of_isEquivariant hB hV hA hG hC hP hM hId hT hGaussPointUnique c c' hW ho hI hV' hov hE hG' hs hu hw η
end GaussCenters

end Desingularization.SemistableReduction.BallFamilies
