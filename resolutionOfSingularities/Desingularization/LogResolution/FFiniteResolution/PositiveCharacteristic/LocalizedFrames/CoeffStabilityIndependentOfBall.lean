import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.ZeroConstantCoeffSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def CoeffStabilityIndependentOfBall : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) T (N : ℕ) (s₁ s₂ : IdealSheaf k A.K) (V₁ V₂ : BirationalSpace k A.K) z p₁ p₂,
  IsCubeOneVariable A B i T N → A.F.IsAdmissibleIdeal A.space s₁ → A.F.IsAdmissibleIdeal A.space s₂ → V₁ ⊆ normalizedBlowup A.space s₁ → V₂ ⊆ normalizedBlowup A.space s₂ → T ∈ z →
  BirationalSubalgebras.IsLocalSubalgebra z → (∃ y ∈ V₁ ∩ V₂, Dominates z (y.map i)) → IsBallPresentationAt i A.boundaryIdeal V₁ ![T] T z p₁ →
  IsBallPresentationAt i A.boundaryIdeal V₂ ![T] T z p₂ → ∀ S : Submodule z B.K, (∀ f ∈ S, HasCoeffsIn S (p₁.τ f)) → ∀ f ∈ S, HasCoeffsIn S (p₂.τ f)

variable {k}
theorem coeffStabilityIndependentOfBall_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : CoeffStabilityIndependentOfBall k := by
  intro A B i T N s₁ s₂ V₁ V₂ z p₁ p₂ hc hs₁ hs₂ hV₁ hV₂ hTz hz ⟨y, ⟨hy₁, hy₂⟩, hyz⟩ hb₁ hb₂ S hS f hf
  obtain ⟨-, R₁, hR₁, hd₁, q₁, hq₁, c₁, hrc₁, he₁⟩ := hb₁
  obtain ⟨-, R₂, hR₂, hd₂, q₂, hq₂, c₂, hrc₂, he₂⟩ := hb₂
  have hvar₁ := (L.normalizedBlowup.var A.F.var hs₁.1).1
  have hvar₂ := (L.normalizedBlowup.var A.F.var hs₂.1).1
  have hloc := BallPresentationCoeffInvariant.isLocalSubalgebra_comap i hz
  have e₁ : R₁ = y := L.var.dom_eq hvar₁ (hV₁ hR₁) (hV₁ hy₁) hloc (BallPresentationCoeffInvariant.dominates_comap_of_dominates_map i hd₁)
    (BallPresentationCoeffInvariant.dominates_comap_of_dominates_map i hyz)
  have e₂ : R₂ = y := L.var.dom_eq hvar₂ (hV₂ hR₂) (hV₂ hy₂) hloc (BallPresentationCoeffInvariant.dominates_comap_of_dominates_map i hd₂)
    (BallPresentationCoeffInvariant.dominates_comap_of_dominates_map i hyz)
  rw [e₁] at hq₁
  rw [e₂] at hq₂
  obtain ⟨Ay, hAy, hyA, -⟩ := L.var.pt hvar₁ (hV₁ hy₁)
  have hpt : BirationalSubalgebras.IsPoint y := ⟨Ay, hAy, hyA⟩
  have hv : IsAlgIndepGenerators i ![T] := BallPresentationCoeffInvariant.isAlgIndepGenerators_singleton_of_adjoin_eq_top hc.indep hc.gen
  obtain ⟨g, hg, hgf⟩ := BallPresentationCoeffInvariant.exists_hasZeroConstantCoeffIn_subst_of_isBallPresentation FC.seriesExpansion_exists FC.hSeriesHomExtension FC.keep L.monomialsMemMono L.sepBasis L.taylorPt i T hv
    (fun R => BirationalSubalgebras.LogCharts.UnitParts.pullback_boundaryIdeal_subset A.F R) hpt hTz hyz.1 hq₁ hq₂
  obtain ⟨hnc₁, h₁, hdet₁⟩ := hrc₁
  obtain ⟨c₁', hnc₁', hinv⟩ := FC.hSeriesHomExtension.inv c₁ (Fin.cast h₁.symm) hnc₁ hdet₁
  have hspan : spanIn z (S : Set B.K) = S := by
    simp [spanIn]
  have hq : q₁.τ f = subst c₁' (p₁.τ f) := by rw [he₁, hinv]
  have h0 : HasCoeffsIn (spanIn z (S : Set B.K)) (p₁.τ f) := by rw [hspan]; exact hS f hf
  have h1 := FC.seriesExpansion_exists.coefIn_subst hnc₁' h0
  rw [← hq] at h1
  have h2 := FC.seriesExpansion_exists.coefIn_subst hg h1
  rw [← hgf] at h2
  have h3 := FC.seriesExpansion_exists.coefIn_subst hrc₂.1 h2
  rw [← he₂, hspan] at h3
  exact h3

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
