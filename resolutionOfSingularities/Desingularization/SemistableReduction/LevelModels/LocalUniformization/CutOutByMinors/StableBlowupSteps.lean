import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeeEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.MonomialBlowupStep
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsLogResolutionOfGoodLocus
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem exists_stable_stepAt_over_normalizedBlowup (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) (c : PresentationChain F F.X) {I J} (hI : c.IsStableIdeal F.X I) (hJ : c.IsStableIdeal F.X J) :
    ∃ I' V, c.IsStableIdeal F.X I' ∧ IsMonomialBlowupStep F I J I' V ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver (normalizedBlowup F.X I') (normalizedBlowup F.X I) := by
  rcases (logCoordinateLocus F I).eq_empty_or_nonempty with he | hne
  · refine ⟨I, ∅, hI, ?_, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩⟩
    intro w R₀ C R S h g _
    exact (show R ∈ (∅ : ModelSpace vk K) from he ▸ ⟨h.1, g⟩).elim
  have hW : F.IsAdmissibleBlowup (normalizedBlowup F.X I) := ⟨I, hI.1, rfl⟩
  obtain ⟨vW, iW, -⟩ := H.nv K j F F.X I F.var F.inv hI.1.1 hI.1.2.1
  obtain ⟨oG, iG, -⟩ := H.go K j F _ hW
  obtain ⟨MI, qM, hM, -⟩ := H.mm K j F _ _ _ hW oG iG (fun R h => h.2) (H.pq K j F _ _ J hW oG hJ.1)
  obtain ⟨c', -, hc'⟩ := H.cl K j F _ _ c I (H.sm K j F) (isOpenSubspace_of_subset F.inv subset_rfl) F.inv hI
  obtain ⟨qC, eC⟩ := H.cu K j F _ _ MI hW oG hne iG qM
  have st := (H.sb K j F _ _ c' hW (isOpenSubspace_of_subset iW subset_rfl) iW).2.1 _ MI oG hne iG qM
    (H.mst K j F _ c' _ MI hπ hW oG fun R h => (hM R h).2)
  obtain ⟨I', d, sI', eN, eP⟩ := H.bb K j F c I c' _ hI hc'
    ⟨qC, fun m hm R hR p hp f hf e => subset_integralClosureIdeal _ _ (st m hm R hR p hp f hf e)⟩
  obtain ⟨-, iV, pV, -⟩ := H.nv K j F _ MI (H.ov K _ _ vW oG hne) iG qM.1 qM.2.1
  refine ⟨I', normalizedBlowup (logCoordinateLocus F I) MI, sI', ?_, ?_⟩
  swap
  · intro R' hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hR'
    exact ⟨R₁, h1, dm⟩
  intro w R₀ C R S h g h'
  have hR : R ∈ logCoordinateLocus F I := ⟨h.1, g⟩
  have un : ∀ R₁ ∈ normalizedBlowup F.X I, Dominates S R₁ → R₁ = R := fun R₁ a b =>
    (existsUnique_isCenterInBlowup H C.tube hI.1).unique ⟨a, hasCenter_of_dominates h'.2 b⟩ h
  have hS := h'.1
  rw [eN] at hS
  obtain ⟨R₁, h1, x, hx, x0, A, hA, s, dm⟩ := hS
  obtain rfl := un R₁ h1 dm
  have e := eC R₁ hR
  have hV : S ∈ normalizedBlowup (logCoordinateLocus F I) MI := ⟨R₁, hR, x, e ▸ hx, x0, A, e ▸ hA, s, dm⟩
  refine ⟨hV, dm.1, MI R₁, d, apply_subset_of_isCoherentIdealSheaf iG qM.1 hR, ?_, ?_, ?_, ?_⟩
  · rw [← C.pullback_eq_span h.2 (C.le_of_center h)]; exact (hM R₁ hR).1
  · refine ⟨_, Set.inter_subset_right (s := MI R₁), SetLike.coe_injective ?_⟩
    exact (span_apply_eq_of_isCoherentIdealSheaf iG qM.1 hR).trans (hM R₁ hR).2
  · have := congrArg (Submodule.span R₁) (eP R₁ h1)
    rwa [C.pullback_eq_span h.2 (C.le_of_center h), span_span, span_idealMul le_rfl, span_idealPow le_rfl, C.pullback_eq_span h.2 (C.le_of_center h), span_span, e] at this
  · obtain ⟨y, hy⟩ := pV S hV
    refine ⟨y, SetLike.coe_injective (Eq.trans ?_ hy)⟩
    unfold pullback Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    congr 2
    ext f
    exact ⟨fun a => ⟨R₁, hR, dm, a⟩, fun ⟨R', a, b, e⟩ => un R' a.1 b ▸ e⟩
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsLogResolutionOfGoodLocus
