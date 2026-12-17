import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem isPoint_of_mem (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} {R : Subalgebra k K}
    (hVv : IsNormalSeparatedVariety V) (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, h1, h2, _⟩ := hV.pt hVv hR
  exact ⟨A, h1, h2⟩

theorem isNoetherianRing_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} {R : Subalgebra k K}
    (hVv : IsNormalSeparatedVariety V) (hR : R ∈ V) : IsNoetherianRing R := (hB.pt (isPoint_of_mem hV hVv hR)).2.2.2.1

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem preserves_wordExpansion_and_forall_mem (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (c : PresentationChain F V) {z : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hl : c.IsPresentationWordAt z l) :
    (∀ p ∈ l, Preserves p.τ z ∧ p.T ∈ z ∧ p.IsGroupLaw) ∧ Preserves (wordExpansion l).τ z := by
  have h1 : ∀ p ∈ l, Preserves p.τ z ∧ p.T ∈ z ∧ p.IsGroupLaw := fun p hp =>
    hC.mapsCoeffsInto_of_isMember c hVv hInv hz ((hC.word_ok c hz hl).1 p hp)
  exact ⟨h1, hA.word_keeps l z.zero_mem (fun p hp => (h1 p hp).1)⟩

theorem isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {z : Subalgebra k K} {ν : K → ℝ} (l : List (LocalPresentation k K))
    (hn : IsNoetherianRing z) (hS : IsNonarchimedeanMulSeminorm z ν) (hk : Preserves (wordExpansion l).τ z) :
    IsNonarchimedeanMulSeminorm z (fun f => gaussNorm ν ((wordExpansion l).τ f)) := by
  obtain ⟨τ, hτ, _⟩ := hA.word_hom l
  haveI := (wordExpansion l).fin
  have hk' : Preserves τ z := fun f hf => by rw [hτ]; exact hk f hf
  have := hG.isNonarchimedeanMulSeminorm_gaussNorm_comp τ hn hS hk'
  simpa only [hτ] using this

theorem gaussNorm_wordExpansion_eq_of_isPresentationWordAt (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (c : PresentationChain F V) {z : Subalgebra k K} {w : SeminormPoint k K}
    {l l' : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hw : w.HasCenterOn z)
    (hl : c.IsPresentationWordAt z l) (hl' : c.IsPresentationWordAt z l') :
    ∀ f ∈ z, gaussNorm w.v ((wordExpansion l).τ f) = gaussNorm w.v ((wordExpansion l').τ f) := by
  intro f hf
  obtain ⟨h1, hk⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl
  obtain ⟨h1', hk'⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl'
  have hS := hG.isNonarchimedeanMulSeminorm_of_hasCenter hw
  have hDD := hC.wordAt_eq c hVv hz le_rfl (fun p hp => (h1 p hp).1) (fun p hp => (h1' p hp).1) hl hl' {f}
  apply le_antisymm
  · exact gaussNorm_le_of_coeffSpan_subset hG hS hk' hk hf (by rw [hDD])
  · exact gaussNorm_le_of_coeffSpan_subset hG hS hk hk' hf (by rw [hDD])

theorem gaussNorm_expansion_eq_of_mem_word (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (c : PresentationChain F V) {z : Subalgebra k K} {w : SeminormPoint k K}
    {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hn : IsNoetherianRing z)
    (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) {p : LocalPresentation k K} (hp : p ∈ l) :
    ∀ f ∈ z, gaussNorm (fun g => gaussNorm w.v ((wordExpansion l).τ g)) (p.τ f) = gaussNorm w.v ((wordExpansion l).τ f) := by
  intro f hf
  obtain ⟨h1, hkw⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl
  have hSw := hG.isNonarchimedeanMulSeminorm_of_hasCenter hw
  have hSν := isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion hA hG l hn hSw hkw
  have hkp : Preserves p.τ z := (h1 p hp).1
  have ht : 0 ≤ gaussNorm w.v ((wordExpansion l).τ f) := gaussNorm_nonneg hG hSw (hkw f hf)
  have hI : ({f} : Set K) ⊆ z := Set.singleton_subset_iff.mpr hf
  have e1 := (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hSw hkw hI ht).mp (fun g hg => by rw [Set.mem_singleton_iff.mp hg])
  have hpw := (hC.word_ok c hz hl).2.1
  have e2 : ∀ g ∈ coeffSpan z p.τ {f}, gaussNorm w.v ((wordExpansion l).τ g) ≤ gaussNorm w.v ((wordExpansion l).τ f) := fun g hg =>
    (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hSw hkw (coeffSpan_subset hkp hI) ht).mpr
      (fun h hh => e1 h ((hA.coeffSpan_expansionOfList l h1 hpw p hp).2 hh)) g hg
  apply le_antisymm
  · exact (hG.gaussNorm_le_iff_coeffSpan_le p.τ hSν hkp hI ht).mpr e2 f rfl
  · have := apply_constantCoeff_le_gaussNorm hG hSν (hkp f hf)
    rwa [p.id0] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
