import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAtCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem gaussNorm_eq_gaussNorm_toFun {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : SeminormPoint k K) (F : MvPowerSeries σ K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F = gaussNorm w.v F := rfl

theorem constantCoeff_wordExpansion (hA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)) (f : K) :
    constantCoeff ((wordExpansion l).τ f) = f := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  rw [← hτ]
  exact hm f

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem exists_point_eq_gaussNorm_wordExpansion (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z : Subalgebra k K} {w : SeminormPoint k K} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hw : w.HasCenterOn z) :
    ∃ η : SeminormPoint k K, η.R ∈ spec z ∧ (∀ l, c.IsPresentationWordAt z l → ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) ∧
      ∃ ξ ∈ spec z, η.HasCenterOn ξ := by
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  obtain ⟨_, hkw⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl
  have hS := isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion hA hG l hn (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hkw
  obtain ⟨η, hηR, hv, ξ, hξ, hc, _⟩ := hG.exists_pt hS
  refine ⟨η, hηR, fun l' hl' f hf => ?_, ξ, hξ, hc⟩
  rw [hv f hf]
  exact gaussNorm_wordExpansion_eq_of_isPresentationWordAt hA hC hG c hVv hInv hz hw hl hl' f hf

theorem support_mem_spec_and_eq_gaussNorm_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V)
    {z : Subalgebra k K} {w η : SeminormPoint k K} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hw : w.HasCenterOn z)
    (hg : c.IsGaussPoint w η) : η.R ∈ spec z ∧ ∀ l, c.IsPresentationWordAt z l → ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f) := by
  obtain ⟨R, hR, hwR, hRη, hηV, l0, hl0, hv⟩ := hg
  obtain rfl : R = z := hP.cen_uniq hVv hR hz hwR hw
  refine ⟨(hV.gen hVv hR).mpr ⟨hηV, hRη⟩, fun l hl f hf => ?_⟩
  rw [hv f hf, gaussNorm_eq_gaussNorm_toFun]
  exact gaussNorm_wordExpansion_eq_of_isPresentationWordAt hA hC hG c hVv hInv hR hwR hl0 hl f hf

theorem isGaussPoint_of_eq_gaussNorm (hV : VarietyProperties k) (c : PresentationChain F V) {z : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)}
    (hVv : IsNormalSeparatedVariety V) (hz : z ∈ V) (hw : w.HasCenterOn z) (hηR : η.R ∈ spec z) (hl : c.IsPresentationWordAt z l)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) : c.IsGaussPoint w η := by
  obtain ⟨h1, h2⟩ := (hV.gen hVv hz).mp hηR
  exact ⟨z, hz, hw, h2, h1, l, hl, hv⟩

theorem eq_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V)
    {z : Subalgebra k K} {w η η' : SeminormPoint k K} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V)
    (hw : w.HasCenterOn z) (hg : c.IsGaussPoint w η) (hg' : c.IsGaussPoint w η') : η = η' := by
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  obtain ⟨h1, h2⟩ := support_mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hw hg
  obtain ⟨h1', h2'⟩ := support_mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hw hg'
  exact hG.pt_ext h1 h1' (fun f hf => by rw [h2 l hl f hf, h2' l hl f hf])
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
