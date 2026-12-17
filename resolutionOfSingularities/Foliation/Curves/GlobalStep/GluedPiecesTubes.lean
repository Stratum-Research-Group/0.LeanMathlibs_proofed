import Foliation.Curves.GlobalStep.GluedNeighbourhoodOfCompact
import Foliation.Curves.GlobalStep.BlowupSeesMinimum

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem sig0_over_structureSpace₀ {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {X W : Model k K}
    {β : IdealSheaf k K} (G : GluingSecondBlowupData D X W β) : ∀ R ∈ G.secondBlowupGlued, ∃ R₀ ∈ G.pairData.structureSpace₀, Dominates R R₀ := by
  rintro R (hR | hR)
  · obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd₁⟩ := hR
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd₂⟩ := hR₁
    refine ⟨R₂, ?_, Seeing.dominates_trans hd₁ hd₂⟩
    rcases hR₂ with h | h
    · exact h.1
    · exact h.1
  · exact ⟨R, hR.1, Seeing.dominates_refl R⟩

theorem tube_posPart_Sig0_eq {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingSecondBlowupData D X W β)
    {p p' : IdealQuotientPresentation k K} (hs : SeesPresentationStrongly W β G.pairData.structureSpace₀ p p') (hN : p'.N = p.N) :
    tube W β (effectiveLocus W p G.secondBlowupGlued) = tube W β G.pairData.chiOrPsiLeOnePart ∩ {w | 0 ≤ p.toFun W β w} ∧
    tube W β (effectiveLocus W p.neg G.secondBlowupGlued) = tube W β G.pairData.chiOrPsiLeOnePart ∩ {w | 0 ≤ - p.toFun W β w} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hJ := G.secondBlowupOpenInModel.1
  have hv : IsNormalVariety (normalizedBlowup W G.secondModelIdeal) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1
  have hv₀ : IsNormalVariety (normalizedBlowup W G.pairData.modelIdeal₀) := ((ChartProperties.normalizedBlowupChartDescription k).var hW G.pairData.isFrameSupportedIdeal_isStructure₀.1.1).1
  have hO₀ : LiesOver (normalizedBlowup W G.pairData.modelIdeal₀) W := ((ChartProperties.normalizedBlowupChartDescription k).var hW G.pairData.isFrameSupportedIdeal_isStructure₀.1.1).2.1.1
  have hopen : IsOpenSubspace G.secondBlowupGlued (normalizedBlowup W G.secondModelIdeal) := G.secondBlowupOpenInModel.2.1
  have hB : IsFrameBlowupModel W β (normalizedBlowup W G.secondModelIdeal) := ⟨G.secondModelIdeal, hJ, rfl⟩
  have hs' : SeesPresentationStrongly W β G.secondBlowupGlued p p' :=
    seesPresentationStrongly_of_forall_dominates hW hv₀ hO₀ G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hs
      (fun R hR => ⟨FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hv (hopen.1 hR), sig0_over_structureSpace₀ G R hR⟩)
  have h0 := strongSeeingOfNeg k K D X W β hX hF _ _ hB hopen p p' hN hs'
  have t1 := (Seeing.strongSeeingSplitsBySign k K D X W β hX hF _ _ hB hopen p p' hs').2.2
  have t2 := (Seeing.strongSeeingSplitsBySign k K D X W β hX hF _ _ hB hopen _ _ h0.2).2.2
  have ht : tube W β G.secondBlowupGlued = tube W β G.pairData.chiOrPsiLeOnePart := G.secondBlowupOpenInModel.2.2
  rw [h0.1, ht] at t2
  rw [ht] at t1
  exact ⟨t1, t2⟩

theorem tube_psiLeLowPart_psiGeHighPart_eq : ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W : Model k K) (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ E : GluingTwoSidedData D X W β, tube W β E.psiLeLowPart = tube W β E.chiOrPsiLeOnePart₀ ∩ {w | E.pairData.ψ w ≤ 16/5} ∧
      tube W β E.psiGeHighPart = tube W β E.chiOrPsiLeOnePart₁ ∩ {w | 19/5 ≤ E.pairData.ψ w} := by
  intro k K _ _ _ _ D X W β hX hF E
  have hq16 : (16/5 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.2.2.2.1
  have hq19 : (19/5 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.2.2.2.2
  have hmir : E.side.pairData.IsMirror E.mirrorSide.pairData := E.isMirror
  have hV : E.mirrorSide.pairData.structureSpace₀ = E.side.pairData.structureSpace₁ := hmir.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · have h := (tube_posPart_Sig0_eq hX hF E.side (E.pairData.seeψ₀ _ hq16) (E.pairData.ψ_N _ hq16)).2
    show tube W β (effectiveLocus W (E.pairData.pψ (16/5)).neg E.side.secondBlowupGlued) = _
    rw [h, E.pairData.ψ_fn _ hq16]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  · have hs : SeesPresentationStrongly W β E.mirrorSide.pairData.structureSpace₀ (E.pairData.pψ (19/5)) (E.pairData.pψm (19/5)) := by
      rw [hV]; exact E.pairData.seeψ₁ _ hq19
    have h := (tube_posPart_Sig0_eq hX hF E.mirrorSide hs (E.pairData.ψ_N _ hq19)).1
    show tube W β (effectiveLocus W (E.pairData.pψ (19/5)) E.mirrorSide.secondBlowupGlued) = _
    rw [h, E.pairData.ψ_fn _ hq19]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

end Foliation.Curves.GlobalStep
