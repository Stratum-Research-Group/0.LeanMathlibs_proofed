import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InvariantPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace GaussNorms
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_presentationWord_of_isGaussPoint (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk) (hM : ModelProperties vk)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V W : ModelSpace vk K} (c : PresentationChain F V)
    (hW : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W) (hInv : F.G.IsCoveredByHomogeneousCharts V) {w η : SeminormPoint vk K} (hwt : w ∈ F.tube V)
    (hg : c.IsGaussPoint w η) : IsSeparatedVariety V ∧ ∃ z ∈ V, w.HasCenter z ∧ ∃ l, c.IsPresentationWordAt z l ∧ η.R ∈ spec z ∧
      (∀ f ∈ z, η.v f = gaussNorm w.v ((expansionOfList l).τ f)) ∧ ∃ ξ ∈ spec z, η.HasCenter ξ := by
  obtain ⟨z, hz, hwz⟩ := hwt.2.2
  have hVv : IsSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨z, hz⟩
  obtain ⟨η0, hηR0, hv0, ξ0, hξ0, hc0⟩ := exists_seminormPoint_eq_gaussNorm hA hC hG hB hV c hVv hInv hz hwz
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  have hg0 := isGaussPoint_of_eq_gaussNorm hV c hVv hz hwz hηR0 hl (hv0 l hl)
  obtain rfl : η = η0 := eq_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg hg0
  exact ⟨hVv, z, hz, hwz, l, hl, hηR0, hv0 l hl, ξ0, hξ0, hc0⟩
end GaussNorms

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsUniqueGaussPoint (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk)
    (hM : ModelProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hSt : StabilityProperties vk) : GlobalPrincipalization.ExistsUniqueGaussPoint vk := by
  intro K _ _ j F W V c hW hVW hInv w hwt
  obtain ⟨z, hz, hwz⟩ := hwt.2.2
  have hVv : IsSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨z, hz⟩
  obtain ⟨η0, hηR0, hv0, _, _, _⟩ := GaussNorms.exists_seminormPoint_eq_gaussNorm hA hC hG hB hV c hVv hInv hz hwz
  obtain ⟨l0, hl0⟩ := hC.word_ex c hVv hz
  have hg0 := GaussNorms.isGaussPoint_of_eq_gaussNorm hV c hVv hz hwz hηR0 hl0 (hv0 l0 hl0)
  refine ⟨⟨η0, hg0, fun η' hg' => GaussNorms.eq_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg' hg0⟩, ?_⟩
  intro η hg
  obtain ⟨_, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussNorms.exists_presentationWord_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  obtain ⟨ht, hn⟩ := GaussNorms.mem_tube_and_idealNorm_eq hA hC hG hB hV hP hM hI hIc hSt c hW hVW hVv hInv hwt hz hwz hl hηR hξz hηξ hv
  refine ⟨ht, hn, fun ξ' hξ' hηξ' p hp f hf => ?_⟩
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  rw [GaussNorms.gaussNorm_eq_gaussNorm_toFun]
  exact GaussNorms.gaussNorm_expansion_eq_self_of_isMember hA hC hG hV c hVv hInv hz (GaussNorms.isPoint_or_isAffineChart_of_mem hB hV hVv hz) hwz hl hξz
    (GaussNorms.isPoint_or_isAffineChart_of_mem hB hV hVv hξV) hηξ hv hp f hf

theorem GaussNorms.gaussPoint_eq_gaussNorm_and_isGenericTranslate (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk)
    (hM : ModelProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ →
    ∀ l, c.IsPresentationWordAt z l → (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) ∧ IsGenericTranslate (expansionOfList l).τ z ξ := by
  intro K _ _ j F V W c hW hVW hInv w hwt η hg z' hz' ξ' hξ' hwz' hηξ' l' hl'
  obtain ⟨hVv, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussNorms.exists_presentationWord_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  obtain rfl : z' = z := hP.cen_uniq hVv hz' hz hwz' hwz
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  have hform := (GaussNorms.mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg).2 l' hl'
  refine ⟨fun f hf => by rw [GaussNorms.gaussNorm_eq_gaussNorm_toFun]; exact hform f hf, ?_⟩
  obtain ⟨τ, hτ, -⟩ := hA.word_hom l'
  have e : ⇑τ = (expansionOfList l').τ := funext hτ
  have hg' := hG.gen τ (GaussNorms.isPoint_of_mem hV hVv hz) (by rw [e]; exact GaussNorms.mapsFieldOfDefinitionToPowerSeries_expansionOfList hC c hz hl')
    (by rw [e]; exact (GaussNorms.mapsCoeffsInto_expansionOfList hA hC c hVv hInv hz hl').2) hwz hηξ hξz
    (fun f hf => by rw [e, GaussNorms.gaussNorm_eq_gaussNorm_toFun]; exact hform f hf)
  rw [e] at hg'
  exact hg'

theorem GaussNorms.isInvariantPoint_of_isGaussPoint (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk)
    (hM : ModelProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → IsInvariantPoint c η.R ∧ c.IsGaussPoint η η ∧
    ∀ ξ ∈ V, η.HasCenter ξ → IsInvariantPoint c ξ := by
  intro K _ _ j F V W c hW hVW hInv w hwt η hg
  obtain ⟨hVv, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussNorms.exists_presentationWord_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  refine ⟨GaussNorms.isInvariantPoint_support hA hC hG hB hV hP c hVv hInv hz hwz hl hηR hξz hηξ hv,
    GaussNorms.isGaussPoint_self_of_eq_gaussNorm hA hC hG hB hV c hVv hInv hz hwz hl hηR hξz hηξ hv, fun ξ' hξ' hηξ' => ?_⟩
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  exact GaussNorms.isInvariantPoint_of_hasCenter hA hC hG hB hV c hVv hInv hz hwz hl hξz hηξ hv

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
