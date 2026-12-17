import Foliation.Curves.GlobalStep.CompactUnionStructureStatements
import Foliation.Curves.GlobalStep.StrongSeeingNeg

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem idl_mulIdeal_comm (I J : IdealSheaf k K) : mulIdeal I J = mulIdeal J I := by
  funext R
  unfold mulIdeal
  congr 1
  ext f
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, mul_comm _ _⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, mul_comm _ _⟩

theorem fn_neg_eq_neg_fn (p : IdealQuotientPresentation k K) (W : Model k K) (β : IdealSheaf k K) : p.neg.toFun W β = fun w => - p.toFun W β w := by
  funext w
  simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.neg]
  ring

end

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem liesOverB_of_centre_on_bModel {W : Model k K} {β J : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (hJ : IsFrameSupportedIdeal W β J)
    {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) (w : AnalyticFrameLocus W β) (hc : w.pt.HasCenter R) : LiesOverB W β R := by
  intro h1
  have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1
  have hvar : IsNormalVariety (normalizedBlowup W J) := hv.1
  have hO : LiesOver (normalizedBlowup W J) W := hv.2.1.1
  have hI : IsCoherentIdeal (normalizedBlowup W J) (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hvar) hO hβ).1
  have hn := (ChartProperties.valuationPointAxioms k).norm_pull (J := β) hW hvar hO hβ ⟨R, hR, hc⟩
  have h := ((ChartProperties.valuationPointAxioms k).norm_ops hvar hI hI ⟨R, hR, hc⟩).2.2.2.2.2.2 R hR hc
  have h2 : idealNorm W β w.pt = Real.exp (-1) := w.2.2
  rw [← hn, h.2 h1] at h2
  have : Real.exp (-1) < 1 := by
    have h3 := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at h3
  linarith

end

end

theorem exists_isMirror : ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W : Model k K) (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingPairData D X W β, ∃ G' : GluingPairData D X W β, G.IsMirror G' := by
  intro k K _ _ _ _ D X W β hX hF G
  have hl0 := strongSeeingOfNeg k K D X W β hX hF
  have hsee : ∀ (J : IdealSheaf k K) (V : Model k K), IsFrameSupportedIdeal W β J ∧ IsPreGoodStructureNear D X W β (G.compactSet₀) (normalizedBlowup W J) V →
      (∀ q ∈ psiThresholds, SeesPresentationStrongly W β V (G.pψ q) (G.pψm q)) →
      ∀ q ∈ psiThresholds, SeesPresentationStrongly W β V (G.pψ (7 - q)).neg (IdealQuotientPresentation.negMin (G.pψ (7 - q)) (G.pψm (7 - q))) :=
    fun J V hs hV q hq => (hl0 (normalizedBlowup W J) V ⟨J, hs.1, rfl⟩ hs.2.2.1.1 (G.pψ (7 - q)) (G.pψm (7 - q))
      (G.ψ_N _ (seven_sub_mem_psiThresholds q hq)) (hV _ (seven_sub_mem_psiThresholds q hq))).2
  have hsee' : ∀ (J : IdealSheaf k K) (V : Model k K), IsFrameSupportedIdeal W β J ∧ IsPreGoodStructureNear D X W β (G.compactSet₁) (normalizedBlowup W J) V →
      (∀ q ∈ psiThresholds, SeesPresentationStrongly W β V (G.pψ q) (G.pψm q)) →
      ∀ q ∈ psiThresholds, SeesPresentationStrongly W β V (G.pψ (7 - q)).neg (IdealQuotientPresentation.negMin (G.pψ (7 - q)) (G.pψm (7 - q))) :=
    fun J V hs hV q hq => (hl0 (normalizedBlowup W J) V ⟨J, hs.1, rfl⟩ hs.2.2.1.1 (G.pψ (7 - q)) (G.pψm (7 - q))
      (G.ψ_N _ (seven_sub_mem_psiThresholds q hq)) (hV _ (seven_sub_mem_psiThresholds q hq))).2
  refine ⟨{
    compactSet₀ := G.compactSet₁, compactSet₁ := G.compactSet₀, modelIdeal₀ := G.modelIdeal₁, modelIdeal₁ := G.modelIdeal₀, structureSpace₀ := G.structureSpace₁, structureSpace₁ := G.structureSpace₀
    ψ := fun w => 7 - G.ψ w, χ := G.χ, pχ := G.pχ, pχm := G.pχm
    pψ := fun q => (G.pψ (7 - q)).neg
    pψm := fun q => IdealQuotientPresentation.negMin (G.pψ (7 - q)) (G.pψm (7 - q))
    isCompact_compactSet₀ := G.isCompact_compactSet₁, isCompact_compactSet₁ := G.isCompact_compactSet₀, isFrameSupportedIdeal_isStructure₀ := G.isFrameSupportedIdeal_isStructure₁, isFrameSupportedIdeal_isStructure₁ := G.isFrameSupportedIdeal_isStructure₀
    ψ_neg := fun w hw => by
      have := G.ψ_big w ⟨Set.union_comm _ _ ▸ hw.1, hw.2⟩
      linarith
    ψ_big := fun w hw => by
      have := G.ψ_neg w ⟨Set.union_comm _ _ ▸ hw.1, hw.2⟩
      linarith
    χ_pos := fun w hw h0 h7 => G.χ_pos w (Set.union_comm _ _ ▸ hw) (by linarith) (by linarith)
    χ_sub := fun w hw => ⟨(G.χ_sub hw).2, (G.χ_sub hw).1⟩
    χ_fn := G.χ_fn, χ_N := G.χ_N
    ψ_fn := fun q hq => by
      show (G.pψ (7 - q)).neg.toFun W β = _
      rw [fn_neg_eq_neg_fn, G.ψ_fn _ (seven_sub_mem_psiThresholds q hq)]
      funext w
      push_cast
      ring
    ψ_N := fun q _ => rfl
    seeβ₀ := G.seeβ₁, seeβ₁ := G.seeβ₀, seeχ₀ := G.seeχ₁, seeχ₁ := G.seeχ₀
    seeψ₀ := hsee' G.modelIdeal₁ G.structureSpace₁ G.isFrameSupportedIdeal_isStructure₁ G.seeψ₁
    seeψ₁ := hsee G.modelIdeal₀ G.structureSpace₀ G.isFrameSupportedIdeal_isStructure₀ G.seeψ₀ }, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q _ => ⟨rfl, rfl⟩⟩

theorem preimageChiNonnegPart₀_preimageChiNonnegPart₁_eq_of_isMirror {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {X W : Model k K}
    {β : IdealSheaf k K} {G G' : GluingPairData D X W β} (h : G.IsMirror G') : G'.preimageChiNonnegPart₀ = G.preimageChiNonnegPart₁ ∧ G'.preimageChiNonnegPart₁ = G.preimageChiNonnegPart₀ := by
  obtain ⟨-, -, hJ0, hJ1, hV0, hV1, -, -, hpχ, -, -⟩ := h
  have hWJ : G'.normalizedBlowupMul = G.normalizedBlowupMul := by
    show normalizedBlowup W (mulIdeal G'.modelIdeal₀ G'.modelIdeal₁) = normalizedBlowup W (mulIdeal G.modelIdeal₀ G.modelIdeal₁)
    rw [hJ0, hJ1, idl_mulIdeal_comm]
  refine ⟨?_, ?_⟩
  · show preimageModel G'.normalizedBlowupMul (effectiveLocus W G'.pχ G'.structureSpace₀) = preimageModel G.normalizedBlowupMul (effectiveLocus W G.pχ G.structureSpace₁)
    rw [hWJ, hpχ, hV0]
  · show preimageModel G'.normalizedBlowupMul (effectiveLocus W G'.pχ G'.structureSpace₁) = preimageModel G.normalizedBlowupMul (effectiveLocus W G.pχ G.structureSpace₀)
    rw [hWJ, hpχ, hV1]

theorem tube_mergeBlowup_over_overlap_eq_chi_nonneg : ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W : Model k K) (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingBlowupData D X W β, tube W β (preimageModel G.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁)) = {w | 0 ≤ G.pairData.χ w} := by
  intro k K _ _ _ _ D X W β hX hF G
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hJ : IsFrameSupportedIdeal W β (mulIdeal G.pairData.modelIdeal₀ G.pairData.modelIdeal₁) := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW G.pairData.isFrameSupportedIdeal_isStructure₀.1 G.pairData.isFrameSupportedIdeal_isStructure₁.1
  rw [← G.mergeBlowupIsNormalizedBlowupOfChiPart.2.2.2]
  apply Set.Subset.antisymm
  · rintro w ⟨R, hR, hc⟩
    exact ⟨R, hR.1, hc⟩
  · rintro w ⟨R, hR, hc⟩
    refine ⟨R, ⟨hR, ?_⟩, hc⟩
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
    have hc₁ : w.pt.HasCenter R₁ := FrameOfVariety.centre_of_dominates hc hd
    have hWJ : R₁ ∈ G.pairData.normalizedBlowupMul := hR₁.1
    have hB : LiesOverB W β R₁ := liesOverB_of_centre_on_bModel hW hβ hJ hWJ w hc₁
    exact ⟨R₁, ⟨hR₁, (G.preimageOpenAndAgreeOverB.2.2 R₁ hWJ hB).1 hR₁⟩, hd⟩

end Foliation.Curves.GlobalStep
