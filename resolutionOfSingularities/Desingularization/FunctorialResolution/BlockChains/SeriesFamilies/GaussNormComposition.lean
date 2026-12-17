import Desingularization.SemistableReduction.BallFamilies.CoeffSpan.CoefficientSpans
import Desingularization.SemistableReduction.SeriesFamilies.GaussNormComposition
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.preservesCoeffs_composeList_of_isPresentationWordAt (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {z : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hInv : F.G.IsCoveredByInvariantCharts V) (hz : z ∈ V) (hl : c.IsPresentationWordAt z l) :
    (∀ p ∈ l, PreservesCoeffs p.τ z ∧ p.T ∈ z ∧ p.IsGroupLaw) ∧ PreservesCoeffs (composeList l).τ z := by
  have h1 : ∀ p ∈ l, PreservesCoeffs p.τ z ∧ p.T ∈ z ∧ p.IsGroupLaw := fun p hp =>
    hC.mapsCoeffsInto_of_isMember c hVv hInv hz ((hC.word_ok c hz hl).1 p hp)
  exact ⟨h1, hA.word_keeps l z.zero_mem (fun p hp => (h1 p hp).1)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.gaussNorm_composeList_eq_of_isPresentationWordAt (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {z : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}
    {l l' : List (LocalPresentation k K)} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hInv : F.G.IsCoveredByInvariantCharts V) (hz : z ∈ V) (hw : w.HasCenter z)
    (hl : c.IsPresentationWordAt z l) (hl' : c.IsPresentationWordAt z l') :
    ∀ f ∈ z, gaussNorm w.v ((composeList l).τ f) = gaussNorm w.v ((composeList l').τ f) := by
  intro f hf
  obtain ⟨h1, hk⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.preservesCoeffs_composeList_of_isPresentationWordAt hA hC c hVv hInv hz hl
  obtain ⟨h1', hk'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.preservesCoeffs_composeList_of_isPresentationWordAt hA hC c hVv hInv hz hl'
  have hS := hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw
  have hDD := hC.wordAt_eq c hVv hz le_rfl (fun p hp => (h1 p hp).1) (fun p hp => (h1' p hp).1) hl hl' {f}
  apply le_antisymm
  · exact gaussNorm_le_of_coeffSpan_subset hG hS hk' hk hf (by rw [hDD])
  · exact gaussNorm_le_of_coeffSpan_subset hG hS hk hk' hf (by rw [hDD])

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.gaussNorm_word_invariant_of_mem (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {z : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}
    {l : List (LocalPresentation k K)} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hInv : F.G.IsCoveredByInvariantCharts V) (hz : z ∈ V) (hn : IsNoetherianRing z)
    (hw : w.HasCenter z) (hl : c.IsPresentationWordAt z l) {p : LocalPresentation k K} (hp : p ∈ l) :
    ∀ f ∈ z, gaussNorm (fun g => gaussNorm w.v ((composeList l).τ g)) (p.τ f) = gaussNorm w.v ((composeList l).τ f) := by
  intro f hf
  obtain ⟨h1, hkw⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.preservesCoeffs_composeList_of_isPresentationWordAt hA hC c hVv hInv hz hl
  have hSw := hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw
  have hSν := isNonarchimedeanMulSeminorm_gaussNorm_composeList hA hG l hn hSw hkw
  have hkp : PreservesCoeffs p.τ z := (h1 p hp).1
  have ht : 0 ≤ gaussNorm w.v ((composeList l).τ f) := gaussNorm_nonneg hG hSw (hkw f hf)
  have hI : ({f} : Set K) ⊆ z := Set.singleton_subset_iff.mpr hf
  have e1 := (hG.gaussNorm_le_iff_coeffSpan_le (composeList l).τ hSw hkw hI ht).mp (fun g hg => by rw [Set.mem_singleton_iff.mp hg])
  have hpw := (hC.word_ok c hz hl).2.1
  have e2 : ∀ g ∈ coeffSpan z p.τ {f}, gaussNorm w.v ((composeList l).τ g) ≤ gaussNorm w.v ((composeList l).τ f) := fun g hg =>
    (hG.gaussNorm_le_iff_coeffSpan_le (composeList l).τ hSw hkw (coeffSpan_subset hkp hI) ht).mpr
      (fun h hh => e1 h ((_root_.Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_word_absorbs l h1 hpw p hp).2 hh)) g hg
  apply le_antisymm
  · exact (hG.gaussNorm_le_iff_coeffSpan_le p.τ hSν hkp hI ht).mpr e2 f rfl
  · have := constantCoeff_le_gaussNorm hG hSν (hkp f hf)
    rwa [p.id0] at this
end
end Desingularization.SemistableReduction.BallFamilies.GaussPoints
