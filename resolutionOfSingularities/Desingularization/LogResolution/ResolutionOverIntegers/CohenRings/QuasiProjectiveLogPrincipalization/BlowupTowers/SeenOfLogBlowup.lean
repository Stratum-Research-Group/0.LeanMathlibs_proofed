import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominationAndHull
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BridgeToExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds in
theorem seenOfLogBlowup_of_minimalExpansionPersists {Λ : Type u} [CommRing Λ] {nt : ℕ} {tb : Fin nt → Λ} (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ)
    (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb) (hME : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion Λ tb)
    (hPZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists Λ tb) : SeenOfLogBlowup Λ tb := by
  intro K _ _ _ j F hsc hπ s t m m' R w hs ht h1 h2 h3 h4 h5 h6 h7 hR hRt _hw hwc
  suffices H : ∃ R₀ ∈ blowupLogRegularLocus F s, Dominates R R₀ ∧ ∃ T : Finset K, (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R₀ ∧
      pullback F.X t R₀ ⊆ spanIn R₀ ↑T ∧ (↑T : Set K) ⊆ pullback F.X t R by
    obtain ⟨R₀, hR₀, hd, T, hTm, htT, hTR⟩ := H
    have hX := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction.exists_chart_of_isNormalVariety F.var
    have htsub : ∀ R ∈ F.X, t R ⊆ R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover F.X t ht.1 hX
    have bdd : BddAbove {x | ∃ R ∈ F.X, w.IsCentredAt R ∧ ∃ f ∈ t R, x = w.v f} := ⟨1, by
      rintro x ⟨R1, hR1, hc1, f, hf, rfl⟩; exact (hc1.2 f (htsub R1 hR1 hf)).1⟩
    have hnn : 0 ≤ idealNorm F.X t w := Real.sSup_nonneg (by rintro x ⟨-, -, -, f, -, rfl⟩; exact w.nonneg f)
    refine ⟨R₀, hR₀.1, hR₀.2, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction.isCentredAt_of_dominates hwc hd, T, hTm, htT, fun χ hχ => ?_⟩
    have hχ' : χ ∈ pullback F.X t R := hTR hχ
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction.localSeminorm_le_of_mem_spanIn hwc (S := {f | ∃ Rx ∈ F.X, Dominates R Rx ∧ f ∈ t Rx}) ?_ hnn ?_ hχ'
    · rintro f ⟨Rx, hRx, hdx, hf⟩; exact hdx.1 (htsub Rx hRx hf)
    · rintro f ⟨Rx, hRx, hdx, hf⟩
      exact le_csSup bdd ⟨Rx, hRx, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction.isCentredAt_of_dominates hwc hdx, f, hf, rfl⟩
  obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominates_of_mem_normalizedBlowup hR
  obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_of_mem_normalizedBlowup hR₁
  have hW : F.IsBlowupModel (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  have hWv : IsNormalVariety (normalizedBlowup F.X s) := (hM.var hW).1
  have hV₀v : IsNormalVariety (blowupLogRegularLocus F s) :=
    hV.openVar K (blowupLogRegularLocus F s) (normalizedBlowup F.X s) hWv ((hGO K j F hsc (normalizedBlowup F.X s) hW).1
      fun R hR _ => Or.inl (TorusFrameHypotheses.isPrincipalAt_pullback_boundaryIdeal hB hI hπ s R hR)) ⟨R₀, hR₀⟩
  have hG₀ : IsGoodOverBase F.X F.π (blowupLogRegularLocus F s) := ⟨F.var, F.idl, hV₀v, fun R hR => exists_dominates_of_mem_normalizedBlowup hR.1, fun R hR => hR.2⟩
  have hV₁v : IsNormalVariety (normalizedBlowup (blowupLogRegularLocus F s) m) := (hN.var hV₀v h1).1
  have hG₁ : IsGoodOverBase F.X F.π (normalizedBlowup (blowupLogRegularLocus F s) m) := by
    refine ⟨F.var, F.idl, hV₁v, fun R hR => ?_, fun R hR => ?_⟩
    · obtain ⟨R', hR', hd⟩ := exists_dominates_of_mem_normalizedBlowup hR
      obtain ⟨R'', hR'', hd'⟩ := exists_dominates_of_mem_normalizedBlowup hR'.1
      exact ⟨R'', hR'', dominates_trans hd hd'⟩
    · obtain ⟨C, -⟩ := (h4 R hR).1
      exact ⟨C⟩
  have hp₀ := Or.inl (b := IsSncAt (pullback F.X F.π) R₀) (TorusFrameHypotheses.isPrincipalAt_pullback_boundaryIdeal hB hI hπ s R₀ hR₀.1)
  have hp₁ := Or.inr (a := IsPrincipalAt (pullback F.X F.π) R₁) (h4 R₁ hR₁).1
  have hQW : F.IsAdmissibleIdeal (normalizedBlowup F.X s) (pullback F.X t) := hM.pullbackIdealQuasiCoherent K j F _ _ t hW (SpanBounds.isOpenSubspace_self hV hWv) ht
  obtain ⟨S, hSf, hSR, -, hS⟩ := MonomialBoundedness.exists_finite_spanIn_eq_of_isCoherentIdeal hWv hQW.1 hR₀.1
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t) := ⟨t, ht, rfl⟩
  have hWtv : IsNormalVariety (normalizedBlowup F.X t) := (hM.var hWt).1
  have hQt : F.IsAdmissibleIdeal (normalizedBlowup F.X t) (pullback F.X t) := hM.pullbackIdealQuasiCoherent K j F _ _ t hWt (SpanBounds.isOpenSubspace_self hV hWtv) ht
  obtain ⟨g, hg⟩ := (hN.var F.var ht.1).2.2.1 R hRt
  have hgM : g ∈ boundaryMonoid (pullback F.X F.π) R := ReductionToBase.LocalMonomialGenerators.mem_boundaryMonoid_of_eq_spanIn_singleton hWtv hQt.1 hQt.2.2 hRt hg
  have key : ∀ f ∈ S, ∃ T₀ : Set K, T₀.Finite ∧ T₀ ⊆ boundaryMonoid (pullback F.X F.π) R₀ ∧ f ∈ spanIn R₀ T₀ ∧
      T₀ ⊆ spanIn R {g} := by
    intro f hf
    have hfR₀ : f ∈ R₀ := hSR hf
    have hfR₁ : f ∈ R₁ := hd₀.1 hfR₀
    obtain ⟨T₀, hT₀f, hT₀m, hfT₀, hT₀min⟩ :=
      hME K F.X F.π (blowupLogRegularLocus F s) F.p F.p_prime F.p_nonunit F.pπ hsc hG₀ R₀ hR₀ hp₀ f hfR₀
    obtain ⟨T₁, hT₁f, hT₁m, hfT₁, hT₁min⟩ :=
      hME K F.X F.π (normalizedBlowup (blowupLogRegularLocus F s) m) F.p F.p_prime F.p_nonunit F.pπ hsc hG₁ R₁ hR₁ hp₁ f hfR₁
    have e1 : T₀ ⊆ spanIn R₁ T₁ :=
      hPZ K F.X F.π (blowupLogRegularLocus F s) m F.p F.p_prime F.p_nonunit F.pπ hsc hG₀ h1 h3 R₀ hR₀ hp₀ f hfR₀ T₀ hT₀f hT₀m hfT₀
        hT₀min R₁ hR₁ hd₀.1 T₁ hT₁m hfT₁
    have hfR : f ∈ spanIn R {g} := by
      rw [← hg]
      refine pullback_subset_of_dominates F.X t (dominates_trans hd₁ hd₀) ?_
      rw [hS]; exact subset_spanIn R₀ S hf
    have e2 : T₁ ⊆ spanIn R {g} :=
      hPZ K F.X F.π (normalizedBlowup (blowupLogRegularLocus F s) m) m' F.p F.p_prime F.p_nonunit F.pπ hsc hG₁ h5 h7 R₁ hR₁ hp₁ f hfR₁ T₁ hT₁f
        hT₁m hfT₁ hT₁min R hR hd₁.1 {g} (Set.singleton_subset_iff.2 hgM) hfR
    refine ⟨T₀, hT₀f, hT₀m, hfT₀, fun x hx => ?_⟩
    have hx1 : x ∈ spanIn R T₁ := spanIn_subset_of_le hd₁.1 T₁ (e1 hx)
    exact spanIn_subset_of_subset_spanIn R e2 hx1
  choose! T₀ hT₀ using key
  have hfin : (⋃ f ∈ S, T₀ f).Finite := Set.Finite.biUnion hSf (fun f hf => (hT₀ f hf).1)
  refine ⟨R₀, hR₀, dominates_trans hd₁ hd₀, hfin.toFinset, ?_, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    intro x hx
    obtain ⟨f, hf, hx⟩ := Set.mem_iUnion₂.1 hx
    exact (hT₀ f hf).2.1 hx
  · rw [Set.Finite.coe_toFinset, hS]
    refine spanIn_subset_of_subset_spanIn R₀ (fun f hf => ?_)
    exact spanIn_mono R₀ (Set.subset_biUnion_of_mem (u := T₀) hf) (hT₀ f hf).2.2.1
  · rw [Set.Finite.coe_toFinset, hg]
    intro x hx
    obtain ⟨f, hf, hx⟩ := Set.mem_iUnion₂.1 hx
    exact (hT₀ f hf).2.2.2 hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
