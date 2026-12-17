import Desingularization.SemistableReduction.SeriesFamilies.GaussFormula
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussNormPresentationWords
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussNorm_composeList_congr (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hV : Desingularization.LogRegularModels.IsNormalVariety V)
    (hI : F.G.IsCoveredByInvariantCharts V) {R : Subalgebra k K} (hR : R ∈ V) {ν : K → ℝ} (hν : IsNonarchimedeanMulSeminorm R ν) {l l' : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) (hl' : c.IsPresentationWordAt R l') : ∀ f ∈ R, gaussNorm ν ((composeList l).τ f) = gaussNorm ν ((composeList l').τ f) := by
  intro f hf
  have hk : ∀ p ∈ l, PreservesCoeffs p.τ R := fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp)).1
  have hk' : ∀ p ∈ l', PreservesCoeffs p.τ R := fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl' p hp)).1
  exact gaussNorm_eq_of_coeffSpan_eq hG hν (preservesCoeffs_composeList hA hk) (preservesCoeffs_composeList hA hk') hf
    (hC.wordAt_eq c hV hR le_rfl hk hk' hl hl' {f})

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.le_and_gaussFormula_of_isGaussPoint (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hV : Desingularization.LogRegularModels.IsNormalVariety V)
    (hI : F.G.IsCoveredByInvariantCharts V) {w η : Desingularization.LogRegularModels.SeminormPoint k K} (hg : c.IsGaussPoint w η) {z : Subalgebra k K} (hz : z ∈ V)
    (hw : w.HasCenter z) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    z ≤ η.R ∧ η.R ∈ V ∧ ∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((composeList l).τ f) := by
  obtain ⟨R, hR, hwR, hRη, hηV, l₀, hl₀, hf⟩ := hg
  obtain rfl := hP.cen_uniq hV hR hz hwR hw
  refine ⟨hRη, hηV, fun f hf' => ?_⟩
  rw [hf f hf']
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussNorm_composeList_congr hA hG hC c hV hI hR (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hl₀ hl f hf'

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussFormula_and_isGenericTranslate (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    (hV' : Desingularization.LogRegularModels.IsNormalVariety V) (hI : F.G.IsCoveredByInvariantCharts V) {w η : Desingularization.LogRegularModels.SeminormPoint k K} (hg : c.IsGaussPoint w η) {z ξ : Subalgebra k K}
    (hz : z ∈ V) (hξ : ξ ∈ V) (hw : w.HasCenter z) (hη : η.HasCenter ξ) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((composeList l).τ f)) ∧ IsGenericTranslate (composeList l).τ z ξ := by
  obtain ⟨hle, -, hf⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.le_and_gaussFormula_of_isGaussPoint hA hG hC hP c hV' hI hg hz hw hl
  exact ⟨hf, isGenericTranslate_of_gaussFormula hB hV hG hP hV' _ hz hξ hle hw hη (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.preservesCoeffs_composeList_of_isPresentationWordAt hA hC hV' hI hz hl) hf⟩

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
