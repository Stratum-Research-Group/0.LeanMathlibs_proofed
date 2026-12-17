import Foliation.Curves.GlobalStep.CommonCentreFromAgreement
import Foliation.Curves.GlobalStep.SeparationSetup

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

theorem continuous_fn_of_isFrameSupported {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] {W : Model k K} {β : IdealSheaf k K}
    (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {p : IdealQuotientPresentation k K} (hp : p.IsFrameSupported W β) : Continuous (p.toFun W β) := by
  have h := ((FrameOfVariety.continuous_negLogIdealNormOnLocus hW hβ hp.1).sub (FrameOfVariety.continuous_negLogIdealNormOnLocus hW hβ hp.2.1)).div_const (p.N : ℝ)
  exact h

theorem tube_Vle_one_eq {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (A : GluingPairData D X W β) :
    tube W β (A.psiLePart 1) = tube W β A.structureSpace₀ ∩ {w | A.ψ w ≤ 1} := by
  have hq1 : (1 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.1
  have h0 := strongSeeingOfNeg k K D X W β hX hF (normalizedBlowup W A.modelIdeal₀) A.structureSpace₀ ⟨A.modelIdeal₀, A.isFrameSupportedIdeal_isStructure₀.1, rfl⟩ A.isFrameSupportedIdeal_isStructure₀.2.2.1.1 (A.pψ 1) (A.pψm 1)
    (A.ψ_N 1 hq1) (A.seeψ₀ 1 hq1)
  have h7 := (Seeing.strongSeeingSplitsBySign k K D X W β hX hF (normalizedBlowup W A.modelIdeal₀) A.structureSpace₀ ⟨A.modelIdeal₀, A.isFrameSupportedIdeal_isStructure₀.1, rfl⟩ A.isFrameSupportedIdeal_isStructure₀.2.2.1.1 _ _ h0.2).2.2
  show tube W β (effectiveLocus W (A.pψ 1).neg A.structureSpace₀) = _
  rw [h7, h0.1, A.ψ_fn 1 hq1]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

end

theorem coveredSet_mem_nhdsSet_Kc : ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W : Model k K) (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ E : GluingTwoSidedData D X W β, E.coveredSet ∈ nhdsSet E.pairData.compactUnion := by
  intro k K _ _ _ _ D X W β hX hF E
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hq1 : (1 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.1
  have hmir : E.side.pairData.IsMirror E.mirrorSide.pairData := E.isMirror
  set A := E.pairData with hA
  set A' := E.mirrorSide.pairData with hA'
  have hV : A'.structureSpace₀ = A.structureSpace₁ := hmir.2.2.2.2.1
  have hψ' : A'.ψ = fun w => 7 - A.ψ w := hmir.2.2.2.2.2.2.1
  have hχ' : A'.χ = A.χ := hmir.2.2.2.2.2.2.2.1

  have hψc : Continuous A.ψ := by
    have h := continuous_fn_of_isFrameSupported hW hβ (A.seeψ₀ 1 hq1).1.1
    rw [A.ψ_fn 1 hq1] at h
    have h2 := h.add (continuous_const : Continuous (fun _ : AnalyticFrameLocus W β => ((1 : ℚ) : ℝ)))
    convert h2 using 1
    funext w
    simp
  have hχc : Continuous A.χ := by
    have h := continuous_fn_of_isFrameSupported hW hβ A.seeχ₀.1.1
    rwa [A.χ_fn] at h

  have d2 := tubeOfChiPartEqNonnegLocus k K D X W β hX hF A
  have d2' := tubeOfChiPartEqNonnegLocus k K D X W β hX hF A'
  rw [hχ'] at d2'
  have t0 := tube_Vle_one_eq hX hF A
  have t1 := tube_Vle_one_eq hX hF A'
  rw [hV, hψ'] at t1
  have sub0 : tube W β A.chiNonnegPart₀ ∪ tube W β (A.psiLePart 1) ⊆ tube W β E.chiOrPsiLeOnePart₀ := by
    rintro w (⟨R, hR, hc⟩ | ⟨R, hR, hc⟩)
    · exact ⟨R, Or.inl hR, hc⟩
    · exact ⟨R, Or.inr hR, hc⟩
  have sub1 : tube W β A'.chiNonnegPart₀ ∪ tube W β (A'.psiLePart 1) ⊆ tube W β E.chiOrPsiLeOnePart₁ := by
    rintro w (⟨R, hR, hc⟩ | ⟨R, hR, hc⟩)
    · exact ⟨R, Or.inl hR, hc⟩
    · exact ⟨R, Or.inr hR, hc⟩
  rw [mem_nhdsSet_iff_forall]
  intro w hw
  by_cases h1 : A.ψ w < 1
  ·
    have hI : w ∈ interiorTube W β A.structureSpace₀ := by
      by_contra hn
      have := A.ψ_big w ⟨hw, hn⟩
      linarith
    refine Filter.mem_of_superset ((isOpen_interior.inter (isOpen_lt hψc continuous_const)).mem_nhds ⟨hI, h1⟩) ?_
    rintro v ⟨hv, hv1⟩
    have hv1' : A.ψ v < 1 := hv1
    refine Or.inl (Or.inl ⟨sub0 (Or.inr ?_), ?_⟩)
    · rw [t0]; exact ⟨interior_subset hv, le_of_lt hv1'⟩
    · show A.ψ v ≤ 16/5
      linarith
  by_cases h6 : 6 < A.ψ w
  ·
    have hI : w ∈ interiorTube W β A.structureSpace₁ := by
      by_contra hn
      have := A.ψ_neg w ⟨hw, hn⟩
      linarith
    refine Filter.mem_of_superset ((isOpen_interior.inter (isOpen_lt continuous_const hψc)).mem_nhds ⟨hI, (show w ∈ {v | 6 < A.ψ v} from h6)⟩) ?_
    rintro v ⟨hv, hv6⟩
    have hv6' : 6 < A.ψ v := hv6
    refine Or.inr ⟨sub1 (Or.inr ?_), ?_⟩
    · rw [t1]; exact ⟨interior_subset hv, show 7 - A.ψ v ≤ 1 by linarith⟩
    · show 19/5 ≤ A.ψ v
      linarith
  ·
    rw [not_lt] at h1 h6
    have hc := A.χ_pos w hw (by linarith) (by linarith)
    refine Filter.mem_of_superset ((isOpen_lt continuous_const hχc).mem_nhds (show w ∈ {v | 0 < A.χ v} from hc)) ?_
    intro v hv
    have hv' : 0 ≤ A.χ v := le_of_lt hv
    by_cases a : A.ψ v ≤ 16/5
    · refine Or.inl (Or.inl ⟨sub0 (Or.inl ?_), a⟩)
      rw [d2.1]; exact hv'
    by_cases b : A.ψ v ≤ 4
    · exact Or.inl (Or.inr ⟨hv', by rw [not_le] at a; linarith, b⟩)
    · rw [not_le] at a b
      refine Or.inr ⟨sub1 (Or.inl ?_), ?_⟩
      · rw [d2'.1]; exact hv'
      · show 19/5 ≤ A.ψ v
        linarith

end Foliation.Curves.GlobalStep
