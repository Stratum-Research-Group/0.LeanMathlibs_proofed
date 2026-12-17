import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.SeeEquivalence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CommonOpenOfLogBlowups
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogResolutionOfLogRegularLocus

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule

universe u

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem exists_isMonomialBlowupAt_liesOver (H : LocalResolutionHypotheses k) (hπ : BoundaryIdealPrincipal F) (c : PresentationChain F F.X) {I J} (hI : c.IsStableIdeal F.X I) (hJ : c.IsStableIdeal F.X J) :
    ∃ I' V, c.IsStableIdeal F.X I' ∧ IsMonomialBlowupAt F I J I' V ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LiesOver (normalizedBlowup F.X I') (normalizedBlowup F.X I) := by
  rcases (logRegularLocus F I).eq_empty_or_nonempty with he | hne
  · refine ⟨I, ∅, hI, ?_, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩⟩
    intro w R₀ C R S h g _
    exact (show R ∈ (∅ : BirationalSpace k K) from he ▸ ⟨h.1, g⟩).elim
  have hW : F.IsNormalizedBlowup (normalizedBlowup F.X I) := ⟨I, hI.1, rfl⟩
  obtain ⟨vW, iW, -⟩ := H.nv K j F F.X I F.var F.inv hI.1.1 hI.1.2.1
  obtain ⟨oG, iG, -⟩ := H.go K j F _ hW
  obtain ⟨MI, qM, hM, -⟩ :=
    H.mm K j F _ _ _ hW oG iG (fun R h => h.2) (H.pq K j F _ _ J hW oG hJ.1)
  obtain ⟨c', -, hc'⟩ :=
    H.cl K j F _ _ c I (H.sm K j F) (isOpenIn_of_subset F.inv subset_rfl) F.inv hI
  obtain ⟨qC, eC⟩ := H.cu K j F _ _ MI hW oG hne iG qM
  have st := (H.sb K j F _ _ c' hW (isOpenIn_of_subset iW subset_rfl) iW).2.1 _ MI oG hne iG qM
    (H.mst K j F _ c' _ MI hπ hW oG fun R h => (hM R h).2)
  obtain ⟨I', d, sI', eN, eP⟩ := H.bb K j F c I c' _ hI hc'
    ⟨qC, fun m hm R hR p hp f hf e => subset_integralClosure _ _ (st m hm R hR p hp f hf e)⟩
  obtain ⟨-, iV, pV, -⟩ := H.nv K j F _ MI (H.ov K _ _ vW oG hne) iG qM.1 qM.2.1
  refine ⟨I', normalizedBlowup (logRegularLocus F I) MI, sI', ?_, ?_⟩
  swap
  · intro R' hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hR'
    exact ⟨R₁, h1, dm⟩
  intro w R₀ C R S h g h'
  have hR : R ∈ logRegularLocus F I := ⟨h.1, g⟩
  have un : ∀ R₁ ∈ normalizedBlowup F.X I, Dominates S R₁ → R₁ = R := fun R₁ a b =>
    (existsUnique_isCenterInBlowup H C.tube hI.1).unique ⟨a, hasCenter_of_dominates h'.2 b⟩ h
  have hS := h'.1
  rw [eN] at hS
  obtain ⟨R₁, h1, x, hx, x0, A, hA, s, dm⟩ := hS
  obtain rfl := un R₁ h1 dm
  have e := eC R₁ hR
  have hV : S ∈ normalizedBlowup (logRegularLocus F I) MI := ⟨R₁, hR, x, e ▸ hx, x0, A, e ▸ hA, s, dm⟩
  refine ⟨hV, dm.1, MI R₁, d, ideal_subset iG qM.1 hR, ?_, ?_, ?_, ?_⟩
  · rw [← C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)]
    exact (hM R₁ hR).1
  · refine ⟨_, Set.inter_subset_right (s := MI R₁), SetLike.coe_injective ?_⟩
    exact (spanIn_eq_self iG qM.1 hR).trans (hM R₁ hR).2
  · have := congrArg (span R₁) (eP R₁ h1)
    rwa [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, span_mulIdeal le_rfl, span_powIdeal le_rfl,
      C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, e] at this
  · obtain ⟨y, hy⟩ := pV S hV
    refine ⟨y, SetLike.coe_injective (Eq.trans ?_ hy)⟩
    unfold pullback spanIn
    congr 2
    ext f
    exact ⟨fun a => ⟨R₁, hR, dm, a⟩, fun ⟨R', a, b, e⟩ => un R' a.1 b ▸ e⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogResolutionOfLogRegularLocus
