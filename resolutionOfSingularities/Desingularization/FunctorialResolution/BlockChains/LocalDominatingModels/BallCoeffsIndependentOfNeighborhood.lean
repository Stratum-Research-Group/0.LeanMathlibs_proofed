import Desingularization.SemistableReduction.LocalDominatingModels.BallCoeffsIndependentOfNeighborhood
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallCoeffsIndependentOfNeighborhood : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) T (N : ℕ) (s₁ s₂ : Desingularization.LogRegularModels.IdealSheaf k A.K) (V₁ V₂ : Desingularization.LogRegularModels.Model k A.K) z p₁ p₂,
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N → A.F.IsAdmissibleIdeal A.space s₁ → A.F.IsAdmissibleIdeal A.space s₂ → V₁ ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space s₁ → V₂ ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space s₂ → T ∈ z →
  BirationalAlgebra.IsLocalSubalgebra z → (∃ y ∈ V₁ ∩ V₂, Desingularization.LogRegularModels.Dominates z (y.map i)) → IsBallPresentationAt i A.uniformizerIdeal V₁ ![T] T z p₁ →
  IsBallPresentationAt i A.uniformizerIdeal V₂ ![T] T z p₂ → ∀ S : Submodule z B.K, (∀ f ∈ S, HasCoeffsIn S (p₁.τ f)) → ∀ f ∈ S, HasCoeffsIn S (p₂.τ f)

variable {k}
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ballCoeffsIndependentOfNeighborhood_of_familyResults (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallCoeffsIndependentOfNeighborhood k := by
  intro A B i T N s₁ s₂ V₁ V₂ z p₁ p₂ hc hs₁ hs₂ hV₁ hV₂ hTz hz ⟨y, ⟨hy₁, hy₂⟩, hyz⟩ hb₁ hb₂ S hS f hf
  obtain ⟨-, R₁, hR₁, hd₁, q₁, hq₁, c₁, hrc₁, he₁⟩ := hb₁
  obtain ⟨-, R₂, hR₂, hd₂, q₂, hq₂, c₂, hrc₂, he₂⟩ := hb₂
  have hvar₁ := (L.normalizedBlowupChartDescription.var A.F.var hs₁.1).1
  have hvar₂ := (L.normalizedBlowupChartDescription.var A.F.var hs₂.1).1
  have hloc := BallPresentationCoeffsIndependent.isLocalSubalgebra_comap i hz
  have e₁ : R₁ = y := L.var.dom_eq hvar₁ (hV₁ hR₁) (hV₁ hy₁) hloc (BallPresentationCoeffsIndependent.dominates_comap_of_dominates_map i hd₁)
    (BallPresentationCoeffsIndependent.dominates_comap_of_dominates_map i hyz)
  have e₂ : R₂ = y := L.var.dom_eq hvar₂ (hV₂ hR₂) (hV₂ hy₂) hloc (BallPresentationCoeffsIndependent.dominates_comap_of_dominates_map i hd₂)
    (BallPresentationCoeffsIndependent.dominates_comap_of_dominates_map i hyz)
  rw [e₁] at hq₁
  rw [e₂] at hq₂
  obtain ⟨Ay, hAy, hyA, -⟩ := L.var.pt hvar₁ (hV₁ hy₁)
  have hpt : BirationalAlgebra.IsPoint y := ⟨Ay, hAy, hyA⟩
  have hv : IsPureTranscendentalBasis i ![T] := BallPresentationCoeffsIndependent.isPureTranscendentalBasis_of_algebraicIndependent hc.indep hc.gen
  obtain ⟨g, hg, hgf⟩ := BallPresentationCoeffsIndependent.exists_subst_expand_eq_of_isBallPresentation FC.seriesExpansion_exists FC.hDeformationExtension FC.keep L.monomialsMemMono L.sepBasis L.taylorPt i T hv
    (fun R => BirationalAlgebra.LogCharts.UnitParts.pull_pi_subset A.F R) hpt hTz hyz.1 hq₁ hq₂
  obtain ⟨hnc₁, h₁, hdet₁⟩ := hrc₁
  obtain ⟨c₁', hnc₁', hinv⟩ := FC.hDeformationExtension.inv c₁ (Fin.cast h₁.symm) hnc₁ hdet₁
  have hspan : Desingularization.LogRegularModels.spanIn z (S : Set B.K) = S := by
    simp [Desingularization.LogRegularModels.spanIn]
  have hq : q₁.τ f = subst c₁' (p₁.τ f) := by rw [he₁, hinv]
  have h0 : HasCoeffsIn (Desingularization.LogRegularModels.spanIn z (S : Set B.K)) (p₁.τ f) := by rw [hspan]; exact hS f hf
  have h1 := FC.seriesExpansion_exists.coefIn_subst hnc₁' h0
  rw [← hq] at h1
  have h2 := FC.seriesExpansion_exists.coefIn_subst hg h1
  rw [← hgf] at h2
  have h3 := FC.seriesExpansion_exists.coefIn_subst hrc₂.1 h2
  rw [← he₂, hspan] at h3
  exact h3

end Desingularization.SemistableReduction.Cubes
