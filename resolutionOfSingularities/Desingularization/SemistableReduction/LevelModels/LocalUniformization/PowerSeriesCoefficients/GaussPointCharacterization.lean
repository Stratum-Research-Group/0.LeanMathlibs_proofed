import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem gaussNorm_eq_gaussNorm_toFun {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : SeminormPoint vk K) (F : MvPowerSeries σ K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F = gaussNorm w.v F := rfl

theorem constantCoeff_expansionOfList (hA : CoeffSpanProperties vk) {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation vk K)) (f : K) :
    constantCoeff ((expansionOfList l).τ f) = f := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  rw [← hτ]
  exact hm f

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}

theorem exists_seminormPoint_eq_gaussNorm (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (c : PresentationChain F V)
    {z : Subalgebra vk.integer K} {w : SeminormPoint vk K} (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V) (hz : z ∈ V) (hw : w.HasCenter z) :
    ∃ η : SeminormPoint vk K, η.R ∈ spec z ∧ (∀ l, c.IsPresentationWordAt z l → ∀ f ∈ z, η.v f = gaussNorm w.v ((expansionOfList l).τ f)) ∧
      ∃ ξ ∈ spec z, η.HasCenter ξ := by
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  have hn := isPoint_or_isAffineChart_of_mem hB hV hVv hz
  obtain ⟨_, hkw⟩ := mapsCoeffsInto_expansionOfList hA hC c hVv hInv hz hl
  have hS := isBoundedMulSeminorm_gaussNorm_expansionOfList hA hG l hn (mapsFieldOfDefinitionToPowerSeries_expansionOfList hC c hz hl) (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) hkw
  have htriv : (∀ c : k, algebraMap k K c ∈ z → gaussNorm w.v ((expansionOfList l).τ (algebraMap k K c)) = ((vk c : NNReal) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → algebraMap k K c ∈ z → gaussNorm w.v ((expansionOfList l).τ (algebraMap k K c)) = 1 := by
    obtain ⟨τ, hτ, -⟩ := hA.word_hom l
    have hC' : ∀ c : k, algebraMap k K c ∈ z → gaussNorm w.v ((expansionOfList l).τ (algebraMap k K c)) = w.v (algebraMap k K c) := by
      intro c hc
      rw [← hτ, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      exact gaussNorm_C hG (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) hc
    rcases w.triv with h | h
    · exact Or.inl fun c hc => (hC' c hc).trans (h c)
    · exact Or.inr fun c hc0 hc => (hC' c hc).trans (h c hc0)
  obtain ⟨η, hηR, hv, ξ, hξ, hc, _⟩ := hG.exists_pt hS htriv
  refine ⟨η, hηR, fun l' hl' f hf => ?_, ξ, hξ, hc⟩
  rw [hv f hf]
  exact gaussNorm_expansionOfList_eq_of_isPresentationWordAt hA hC hG c hVv hInv hz hw hl hl' f hf

theorem mem_spec_and_eq_gaussNorm_of_isGaussPoint (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk) (c : PresentationChain F V)
    {z : Subalgebra vk.integer K} {w η : SeminormPoint vk K} (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V) (hz : z ∈ V) (hw : w.HasCenter z)
    (hg : c.IsGaussPoint w η) : η.R ∈ spec z ∧ ∀ l, c.IsPresentationWordAt z l → ∀ f ∈ z, η.v f = gaussNorm w.v ((expansionOfList l).τ f) := by
  obtain ⟨R, hR, hwR, hRη, hηV, l0, hl0, hv⟩ := hg
  obtain rfl : R = z := hP.cen_uniq hVv hR hz hwR hw
  refine ⟨(hV.gen hVv hR).mpr ⟨hηV, hRη⟩, fun l hl f hf => ?_⟩
  rw [hv f hf, gaussNorm_eq_gaussNorm_toFun]
  exact gaussNorm_expansionOfList_eq_of_isPresentationWordAt hA hC hG c hVv hInv hR hwR hl0 hl f hf

theorem isGaussPoint_of_eq_gaussNorm (hV : VarietyProperties vk) (c : PresentationChain F V) {z : Subalgebra vk.integer K} {w η : SeminormPoint vk K} {l : List (LocalPresentation vk K)}
    (hVv : IsSeparatedVariety V) (hz : z ∈ V) (hw : w.HasCenter z) (hηR : η.R ∈ spec z) (hl : c.IsPresentationWordAt z l)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((expansionOfList l).τ f)) : c.IsGaussPoint w η := by
  obtain ⟨h1, h2⟩ := (hV.gen hVv hz).mp hηR
  exact ⟨z, hz, hw, h2, h1, l, hl, hv⟩

theorem eq_of_isGaussPoint (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk) (c : PresentationChain F V)
    {z : Subalgebra vk.integer K} {w η η' : SeminormPoint vk K} (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V) (hz : z ∈ V)
    (hw : w.HasCenter z) (hg : c.IsGaussPoint w η) (hg' : c.IsGaussPoint w η') : η = η' := by
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  obtain ⟨h1, h2⟩ := mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hw hg
  obtain ⟨h1', h2'⟩ := mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hw hg'
  exact hG.pt_ext h1 h1' (fun f hf => by rw [h2 l hl f hf, h2' l hl f hf])
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
