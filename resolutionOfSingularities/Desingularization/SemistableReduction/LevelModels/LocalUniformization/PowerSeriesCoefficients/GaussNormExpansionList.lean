import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormSpanMonotone
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isPoint_of_mem (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} {R : Subalgebra vk.integer K}
    (hVv : IsSeparatedVariety V) (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, h1, h2, _⟩ := hV.pt hVv hR
  exact ⟨A, h1, h2⟩

theorem isPoint_or_isAffineChart_of_mem (_hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} {R : Subalgebra vk.integer K}
    (hVv : IsSeparatedVariety V) (hR : R ∈ V) : IsPoint R ∨ GlobalPrincipalization.IsAffineChart R := Or.inl (isPoint_of_mem hV hVv hR)

theorem coeff_expansionOfList_mem_subfield {K : Type u} [Field K] [Algebra k K] (K₀ : Subfield K) :
    ∀ l : List (LocalPresentation vk K), (∀ p ∈ l, ∀ f ∈ K₀, ∀ d, coeff d (p.τ f) ∈ K₀) → ∀ f ∈ K₀, ∀ d, coeff d ((expansionOfList l).τ f) ∈ K₀
  | [], _, f, hf, d => by
    classical
    change coeff d (C f) ∈ K₀
    rw [coeff_C]
    split_ifs
    · exact hf
    · exact K₀.zero_mem
  | p :: l, h, f, hf, d =>
    h p List.mem_cons_self _ (coeff_expansionOfList_mem_subfield K₀ l (fun q hq => h q (List.mem_cons_of_mem _ hq)) f hf _) _

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}

theorem mapsCoeffsInto_expansionOfList (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (c : PresentationChain F V) {z : Subalgebra vk.integer K} {l : List (LocalPresentation vk K)}
    (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V) (hz : z ∈ V) (hl : c.IsPresentationWordAt z l) :
    (∀ p ∈ l, MapsCoeffsInto p.τ z ∧ p.T ∈ z ∧ p.HasGroupLaw) ∧ MapsCoeffsInto (expansionOfList l).τ z := by
  have h1 : ∀ p ∈ l, MapsCoeffsInto p.τ z ∧ p.T ∈ z ∧ p.HasGroupLaw := fun p hp =>
    hC.mapsCoeffsInto_of_isMember c hVv hInv hz ((hC.word_ok c hz hl).1 p hp)
  exact ⟨h1, hA.word_keeps l z.zero_mem (fun p hp => (h1 p hp).1)⟩

theorem mapsFieldOfDefinitionToPowerSeries_expansionOfList (hC : ChainProperties vk) (c : PresentationChain F V) {z : Subalgebra vk.integer K} {l : List (LocalPresentation vk K)} (hz : z ∈ V)
    (hl : c.IsPresentationWordAt z l) : MapsFieldOfDefinitionToPowerSeries vk (expansionOfList l).τ := by
  obtain ⟨K₀, hK₀, htor, hfam, -⟩ := c.lev
  refine ⟨K₀, hK₀, coeff_expansionOfList_mem_subfield K₀ l fun p hp => ?_⟩
  rcases (hC.word_ok c hz hl).1 p hp with rfl | ⟨m, hm, i, rfl, -⟩
  · exact htor
  · exact (hfam m hm i).2

theorem isBoundedMulSeminorm_gaussNorm_expansionOfList (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) {z : Subalgebra vk.integer K} {ν : K → ℝ} (l : List (LocalPresentation vk K))
    (hn : IsPoint z ∨ GlobalPrincipalization.IsAffineChart z) (hlv : MapsFieldOfDefinitionToPowerSeries vk (expansionOfList l).τ) (hS : IsBoundedMulSeminorm z ν) (hk : MapsCoeffsInto (expansionOfList l).τ z) :
    IsBoundedMulSeminorm z (fun f => gaussNorm ν ((expansionOfList l).τ f)) := by
  obtain ⟨τ, hτ, _⟩ := hA.word_hom l
  haveI := (expansionOfList l).fin
  have hk' : MapsCoeffsInto τ z := fun f hf => by rw [hτ]; exact hk f hf
  have hlv' : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by rw [show ⇑τ = (expansionOfList l).τ from funext hτ]; exact hlv
  have := hG.gaussNorm_comp_isBoundedMulSeminorm τ hn hlv' hS hk'
  simpa only [hτ] using this

theorem gaussNorm_expansionOfList_eq_of_isPresentationWordAt (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (c : PresentationChain F V) {z : Subalgebra vk.integer K} {w : SeminormPoint vk K}
    {l l' : List (LocalPresentation vk K)} (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V) (hz : z ∈ V) (hw : w.HasCenter z)
    (hl : c.IsPresentationWordAt z l) (hl' : c.IsPresentationWordAt z l') :
    ∀ f ∈ z, gaussNorm w.v ((expansionOfList l).τ f) = gaussNorm w.v ((expansionOfList l').τ f) := by
  intro f hf
  obtain ⟨h1, hk⟩ := mapsCoeffsInto_expansionOfList hA hC c hVv hInv hz hl
  obtain ⟨h1', hk'⟩ := mapsCoeffsInto_expansionOfList hA hC c hVv hInv hz hl'
  have hS := hG.isBoundedMulSeminorm_toFun_of_hasCenter hw
  have hDD := hC.wordAt_eq c hVv hz le_rfl (fun p hp => (h1 p hp).1) (fun p hp => (h1' p hp).1) hl hl' {f}
  apply le_antisymm
  · exact gaussNorm_le_of_coeffSpan_subset hG hS hk' hk hf (by rw [hDD])
  · exact gaussNorm_le_of_coeffSpan_subset hG hS hk hk' hf (by rw [hDD])

theorem gaussNorm_expansion_eq_gaussNorm_word (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (c : PresentationChain F V) {z : Subalgebra vk.integer K} {w : SeminormPoint vk K}
    {l : List (LocalPresentation vk K)} (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V) (hz : z ∈ V) (hn : IsPoint z ∨ GlobalPrincipalization.IsAffineChart z)
    (hw : w.HasCenter z) (hl : c.IsPresentationWordAt z l) {p : LocalPresentation vk K} (hp : p ∈ l) :
    ∀ f ∈ z, gaussNorm (fun g => gaussNorm w.v ((expansionOfList l).τ g)) (p.τ f) = gaussNorm w.v ((expansionOfList l).τ f) := by
  intro f hf
  obtain ⟨h1, hkw⟩ := mapsCoeffsInto_expansionOfList hA hC c hVv hInv hz hl
  have hSw := hG.isBoundedMulSeminorm_toFun_of_hasCenter hw
  have hSν := isBoundedMulSeminorm_gaussNorm_expansionOfList hA hG l hn (mapsFieldOfDefinitionToPowerSeries_expansionOfList hC c hz hl) hSw hkw
  have hkp : MapsCoeffsInto p.τ z := (h1 p hp).1
  have ht : 0 ≤ gaussNorm w.v ((expansionOfList l).τ f) := gaussNorm_nonneg hG hSw (hkw f hf)
  have hI : ({f} : Set K) ⊆ z := Set.singleton_subset_iff.mpr hf
  have e1 := (hG.gaussNorm_le_iff_coeffSpan_le (expansionOfList l).τ hSw hkw hI ht).mp (fun g hg => by rw [Set.mem_singleton_iff.mp hg])
  have hpw := (hC.word_ok c hz hl).2.1
  have e2 : ∀ g ∈ coeffSpan z p.τ {f}, gaussNorm w.v ((expansionOfList l).τ g) ≤ gaussNorm w.v ((expansionOfList l).τ f) := fun g hg =>
    (hG.gaussNorm_le_iff_coeffSpan_le (expansionOfList l).τ hSw hkw (coeffSpan_subset hkp hI) ht).mpr
      (fun h hh => e1 h ((hA.coeffSpan_expansionOfList l h1 hpw p hp).2 hh)) g hg
  apply le_antisymm
  · exact (hG.gaussNorm_le_iff_coeffSpan_le p.τ hSν hkp hI ht).mpr e2 f rfl
  · have := constantCoeff_le_gaussNorm hG hSν (hkp f hf)
    rwa [p.id0] at this
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
