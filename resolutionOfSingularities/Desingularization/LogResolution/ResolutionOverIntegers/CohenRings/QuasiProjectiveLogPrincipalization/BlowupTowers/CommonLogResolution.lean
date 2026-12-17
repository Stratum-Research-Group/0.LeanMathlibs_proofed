import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.CommonLogDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TubeCoveredByUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorCentering end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorCentering

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace RadiusTorsorExistence
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorCentering

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorExistence.seenOnCommonLogResolution (Λ : Type u) [CommRing Λ] {nb : ℕ} {tb : Fin nb → Λ} (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ) (hME : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion Λ tb) (hPZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists Λ tb) :
    SeenOnCommonLogResolution Λ tb := by
  intro K _ _ _ j F hsc hπ Y₁ Y₂ Y m₁ m₂ I₁ I₂ w hY₁m hY₂m hinv₁ hinv₂ hg₁ hg₂ h11 h12 h13 h14 h21 h22 h23 h24 hQ₁ hV₁ hQ₂
    hV₂ hYY₁ hYY₂ hwL hcen
  obtain ⟨W₁, hW₁, hY₁W₁⟩ := hY₁m
  obtain ⟨W₂, hW₂, hY₂W₂⟩ := hY₂m
  obtain ⟨RY, hRY, hcY⟩ := hcen
  have hW₁v := (hM.var hW₁).1
  have hW₂v := (hM.var hW₂).1
  have hY₁v : IsNormalVariety Y₁ := hV.openVar K Y₁ W₁ hW₁v hY₁W₁ ⟨RY, hYY₁.1 hRY⟩
  have hY₂v : IsNormalVariety Y₂ := hV.openVar K Y₂ W₂ hW₂v hY₂W₂ ⟨RY, hYY₂.1 hRY⟩
  have hwT : w ∈ F.tube F.X := hwL.1
  obtain ⟨R₁, hR₁, hc₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup hN hM hW₁ hY₁W₁ hinv₁ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isAdmissibleIdeal_of_isMonomialIdealAt hV hI hY₁v h11 h12 h13) hwT
    (hYY₁.1 hRY) hcY
  obtain ⟨R₂, hR₂, hc₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup hN hM hW₂ hY₂W₂ hinv₂ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isAdmissibleIdeal_of_isMonomialIdealAt hV hI hY₂v h21 h22 h23) hwT
    (hYY₂.1 hRY) hcY
  obtain ⟨R₂', hR₂'Y, hd₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.exists_dominates_of_mem_normalizedBlowup hR₂
  have e2 : R₂' = RY := hP.cen_uniq hY₂v hR₂'Y (hYY₂.1 hRY) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere.isCentredAt_of_dominates hc₂ hd₂) hcY
  rw [e2] at hd₂
  obtain ⟨R₁', hR₁'Y, hd₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.exists_dominates_of_mem_normalizedBlowup hR₁
  have e1 : R₁' = RY := hP.cen_uniq hY₁v hR₁'Y (hYY₁.1 hRY) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere.isCentredAt_of_dominates hc₁ hd₁) hcY
  rw [e1] at hd₁
  obtain ⟨J₂, hJ₂, rfl⟩ := hW₂
  obtain ⟨R0, hR0, hd0⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.exists_dominates_of_mem_normalizedBlowup (hY₂W₂.1 (hYY₂.1 hRY))
  have hG : IsGoodOverBase F.X F.π Y₂ :=
    ⟨F.var, F.idl, hY₂v, fun R hR => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.exists_dominates_of_mem_normalizedBlowup (hY₂W₂.1 hR), fun R hR => hg₂ R hR⟩
  have hpr := Or.inl (b := IsSncAt (pullback F.X F.π) RY) (TorusFrameHypotheses.isPrincipalAt_pullback_boundaryIdeal hB hI hπ J₂ RY (hY₂W₂.1 (hYY₂.1 hRY)))
  have hQW : F.IsAdmissibleIdeal (normalizedBlowup F.X J₂) (pullback F.X I₂) :=
    hM.pullbackIdealQuasiCoherent K j F _ _ I₂ ⟨J₂, hJ₂, rfl⟩ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.isOpenSubspace_self hV hW₂v) hQ₂
  obtain ⟨S, hSf, hSR, -, hS⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_finite_spanIn_eq_of_isCoherentIdeal hW₂v hQW.1 (hY₂W₂.1 (hYY₂.1 hRY))
  have hR₂I : R₂ ∈ normalizedBlowup F.X I₂ := hV₂.1 hR₂
  have hWt : F.IsBlowupModel (normalizedBlowup F.X I₂) := ⟨I₂, hQ₂, rfl⟩
  have hWtv := (hM.var hWt).1
  have hQt : F.IsAdmissibleIdeal (normalizedBlowup F.X I₂) (pullback F.X I₂) := hM.pullbackIdealQuasiCoherent K j F _ _ I₂ hWt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.isOpenSubspace_self hV hWtv) hQ₂
  obtain ⟨g, hg⟩ := (hN.var F.var hQ₂.1).2.2.1 R₂ hR₂I
  have hgM : g ∈ boundaryMonoid (pullback F.X F.π) R₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.mem_boundaryMonoid_of_eq_spanIn_singleton hWtv hQt.1 hQt.2.2 hR₂I hg
  have hvg : ∀ x ∈ spanIn R₂ {g}, w.v x ≤ idealNorm F.X I₂ w := by
    intro x hx
    obtain ⟨hWtvar, hWtmod, -, -⟩ := hN.var F.var hQ₂.1
    rw [← hP.norm_pull F.var hWtvar hWtmod.1 hQ₂.1 ⟨R₂, hR₂I, hc₂⟩]
    exact (hP.norm hWtvar hR₂I hc₂ (Set.finite_singleton g) (Set.singleton_nonempty g)
      (Set.singleton_subset_iff.2 hgM.1) hg).2 x (hg ▸ hx)
  have key : ∀ f ∈ S, ∃ T₀ : Set K, T₀.Finite ∧ T₀ ⊆ boundaryMonoid (pullback F.X F.π) RY ∧ f ∈ spanIn RY T₀ ∧
      T₀ ⊆ spanIn R₂ {g} := by
    intro f hf
    have hfR : f ∈ RY := hSR hf
    obtain ⟨T₀, hT₀f, hT₀m, hfT₀, hT₀min⟩ :=
      hME K F.X F.π Y₂ F.p F.p_prime F.p_nonunit F.pπ hsc hG RY (hYY₂.1 hRY) hpr f hfR
    have hfR₂ : f ∈ spanIn R₂ {g} := by
      rw [← hg]; refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.pullback_subset_of_dominates F.X I₂ hd₂ ?_; rw [hS]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.subset_spanIn RY S hf
    exact ⟨T₀, hT₀f, hT₀m, hfT₀, hPZ K F.X F.π Y₂ m₂ F.p F.p_prime F.p_nonunit F.pπ hsc hG h21 h23 RY (hYY₂.1 hRY) hpr
      f hfR T₀ hT₀f hT₀m hfT₀ hT₀min R₂ hR₂ hd₂.1 {g} (Set.singleton_subset_iff.2 hgM) hfR₂⟩
  choose! T₀ hT₀ using key
  have hfin : (⋃ f ∈ S, T₀ f).Finite := Set.Finite.biUnion hSf (fun f hf => (hT₀ f hf).1)
  refine ⟨R₁, hV₁.1 hR₁, ⟨(h14 R₁ hR₁).1.choose⟩, hc₁, hfin.toFinset, ?_, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    intro x hx
    obtain ⟨f, hf, hx⟩ := Set.mem_iUnion₂.1 hx
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorCentering.mem_boundaryMonoid_pullback_of_dominates hP F hc₁ hR0 hd0 hcY hd₁ ((hT₀ f hf).2.1 hx)
  · rw [Set.Finite.coe_toFinset]
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorCentering.pullback_subset_spanIn_of_dominates hP F hc₁ hR0 hd0 hcY hd₁ ?_
    rw [hS]
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.spanIn_subset_of_subset_spanIn RY (fun f hf => ?_)
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.spanIn_mono RY (Set.subset_biUnion_of_mem (u := T₀) hf) (hT₀ f hf).2.2.1
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨f, hf, hx⟩ := Set.mem_iUnion₂.1 hx
    exact hvg x ((hT₀ f hf).2.2.2 hx)

end RadiusTorsorExistence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
