import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallPresentationSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def BallPresentationStabilityIndependent : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) T (N : ℕ) (s₁ s₂ : IdealSheaf vk A.K) (V₁ V₂ : ModelSpace vk A.K) z p₁ p₂,
  IsCubeInOneVariable A B i T N → A.F.IsAdmissibleIdeal A.variety s₁ → A.F.IsAdmissibleIdeal A.variety s₂ → V₁ ⊆ normalizedBlowup A.variety s₁ → V₂ ⊆ normalizedBlowup A.variety s₂ → T ∈ z →
  CommutativeAlgebra.IsLocalSubalgebra z → (∃ y ∈ V₁ ∩ V₂, Dominates z (y.map (i.restrictScalars vk.integer))) → IsBallPresentationAt i A.boundaryIdeal V₁ ![T] T z p₁ →
  IsBallPresentationAt i A.boundaryIdeal V₂ ![T] T z p₂ → ∀ S : Submodule z B.K, (∀ f ∈ S, HasCoeffsIn S (p₁.τ f)) → ∀ f ∈ S, HasCoeffsIn S (p₂.τ f)

variable {vk}
theorem ballPresentationStabilityIndependent_of_familyLemmas (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) : BallPresentationStabilityIndependent vk := by
  intro A B i T N s₁ s₂ V₁ V₂ z p₁ p₂ hc hs₁ hs₂ hV₁ hV₂ hTz hz ⟨y, ⟨hy₁, hy₂⟩, hyz⟩ hb₁ hb₂ S hS f hf
  obtain ⟨-, R₁, hR₁, hd₁, q₁, hq₁, c₁, hrc₁, he₁⟩ := hb₁
  obtain ⟨-, R₂, hR₂, hd₂, q₂, hq₂, c₂, hrc₂, he₂⟩ := hb₂
  have hvar₁ := (L.normalizedBlowup_properties.var A.F.var hs₁.1).1
  have hvar₂ := (L.normalizedBlowup_properties.var A.F.var hs₂.1).1
  have hloc := BallPresentationCoeffsIndependent.isLocalSubalgebra_comap i hz
  have e₁ : R₁ = y := L.var.dom_eq hvar₁ (hV₁ hR₁) (hV₁ hy₁) hloc (BallPresentationCoeffsIndependent.dominates_comap_of_dominates_map i hd₁)
    (BallPresentationCoeffsIndependent.dominates_comap_of_dominates_map i hyz)
  have e₂ : R₂ = y := L.var.dom_eq hvar₂ (hV₂ hR₂) (hV₂ hy₂) hloc (BallPresentationCoeffsIndependent.dominates_comap_of_dominates_map i hd₂)
    (BallPresentationCoeffsIndependent.dominates_comap_of_dominates_map i hyz)
  rw [e₁] at hq₁
  rw [e₂] at hq₂
  obtain ⟨Ay, hAy, hyA, -⟩ := L.var.pt hvar₁ (hV₁ hy₁)
  have hpt : CommutativeAlgebra.IsPoint y := ⟨Ay, hAy, hyA⟩
  have hv : IsPureTranscendentalGeneratedBy i ![T] := BallPresentationCoeffsIndependent.isPureTranscendentalGeneratedBy_of_adjoin_eq_top hc.indep hc.gen
  obtain ⟨g, hg, hgf⟩ := BallPresentationCoeffsIndependent.exists_subst_expansion_eq_of_isBallPresentation FC.seriesExpansion_exists FC.hSeriesExtension FC.keep L.monomialsMemMono L.sepBasis L.taylorPt FC.transLev i T hv
    (fun R => CommutativeAlgebra.LogCharts.UnitParts.pullback_boundaryIdeal_subset A.F R) hpt hTz hyz.1 hq₁ hq₂
  obtain ⟨hnc₁, h₁, hdet₁⟩ := hrc₁
  obtain ⟨c₁', hnc₁', hinv⟩ := FC.hSeriesExtension.inv c₁ (Fin.cast h₁.symm) (fun j => ⟨(hnc₁ j).1, (hnc₁ j).2.1⟩) hdet₁
  have hspan : span z (S : Set B.K) = S := by
    exact congrArg SetLike.coe (Submodule.span_eq _)
  have hq : q₁.τ f = subst c₁' (p₁.τ f) := by rw [he₁, hinv]
  have h0 : HasCoeffsIn (span z (S : Set B.K)) (p₁.τ f) := by rw [hspan]; exact hS f hf
  have h1 := FC.seriesExpansion_exists.coefIn_subst hnc₁' h0
  rw [← hq] at h1
  have h2 := FC.seriesExpansion_exists.coefIn_subst hg h1
  rw [← hgf] at h2
  have h3 := FC.seriesExpansion_exists.coefIn_subst (fun j => ⟨(hrc₂.1 j).1, (hrc₂.1 j).2.1⟩) h2
  rw [← he₂, hspan] at h3
  exact h3

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
