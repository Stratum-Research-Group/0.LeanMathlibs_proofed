import Desingularization.SemistableReduction.SeriesFamilies.GaussPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussNormExpand
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.exists_gaussPoint (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    {z : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hInv : F.G.IsCoveredByInvariantCharts V) (hz : z ∈ V) (hw : w.HasCenter z) :
    ∃ η : Desingularization.LogRegularModels.SeminormPoint k K, η.R ∈ Desingularization.LogRegularModels.spec z ∧ (∀ l, c.IsPresentationWordAt z l → ∀ f ∈ z, η.v f = gaussNorm w.v ((composeList l).τ f)) ∧
      ∃ ξ ∈ Desingularization.LogRegularModels.spec z, η.HasCenter ξ := by
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  obtain ⟨_, hkw⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.preservesCoeffs_composeList_of_isPresentationWordAt hA hC c hVv hInv hz hl
  have hS := isNonarchimedeanMulSeminorm_gaussNorm_composeList hA hG l hn (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hkw
  obtain ⟨η, hηR, hv, ξ, hξ, hc, _⟩ := hG.exists_pt hS
  refine ⟨η, hηR, fun l' hl' f hf => ?_, ξ, hξ, hc⟩
  rw [hv f hf]
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.gaussNorm_composeList_eq_of_isPresentationWordAt hA hC hG c hVv hInv hz hw hl hl' f hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.mem_spec_and_gaussFormula_of_isGaussPoint (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (hV : NormalVarietyProperties k) (hP : SeminormPointProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    {z : Subalgebra k K} {w η : Desingularization.LogRegularModels.SeminormPoint k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hInv : F.G.IsCoveredByInvariantCharts V) (hz : z ∈ V) (hw : w.HasCenter z)
    (hg : c.IsGaussPoint w η) : η.R ∈ Desingularization.LogRegularModels.spec z ∧ ∀ l, c.IsPresentationWordAt z l → ∀ f ∈ z, η.v f = gaussNorm w.v ((composeList l).τ f) := by
  obtain ⟨R, hR, hwR, hRη, hηV, l0, hl0, hv⟩ := hg
  obtain rfl : R = z := hP.cen_uniq hVv hR hz hwR hw
  refine ⟨(hV.gen hVv hR).mpr ⟨hηV, hRη⟩, fun l hl f hf => ?_⟩
  rw [hv f hf, gaussNorm_eq_gaussNorm_valuation]
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.gaussNorm_composeList_eq_of_isPresentationWordAt hA hC hG c hVv hInv hR hwR hl0 hl f hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isGaussPoint_of_gaussFormula (hV : NormalVarietyProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {z : Subalgebra k K} {w η : Desingularization.LogRegularModels.SeminormPoint k K} {l : List (LocalPresentation k K)}
    (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hz : z ∈ V) (hw : w.HasCenter z) (hηR : η.R ∈ Desingularization.LogRegularModels.spec z) (hl : c.IsPresentationWordAt z l)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((composeList l).τ f)) : c.IsGaussPoint w η := by
  obtain ⟨h1, h2⟩ := (hV.gen hVv hz).mp hηR
  exact ⟨z, hz, hw, h2, h1, l, hl, hv⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isGaussPoint_unique (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (hV : NormalVarietyProperties k) (hP : SeminormPointProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    {z : Subalgebra k K} {w η η' : Desingularization.LogRegularModels.SeminormPoint k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hInv : F.G.IsCoveredByInvariantCharts V) (hz : z ∈ V)
    (hw : w.HasCenter z) (hg : c.IsGaussPoint w η) (hg' : c.IsGaussPoint w η') : η = η' := by
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.mem_spec_and_gaussFormula_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hw hg
  obtain ⟨h1', h2'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.mem_spec_and_gaussFormula_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hw hg'
  exact hG.pt_ext h1 h1' (fun f hf => by rw [h2 l hl f hf, h2' l hl f hf])
end
end Desingularization.SemistableReduction.BallFamilies.GaussPoints
