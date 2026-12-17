import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.SemistableModelDefs
open AlgebraicGeometry
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem isDiscreteValuationRingStalkOffOpenOfRegularDvr : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsDiscreteValuationRingStalkOffOpenOfRegularDvr.{u} := by
  intro hFieldOrDvr B _ hreg V hV t ht
  obtain ⟨hR, hd⟩ := hreg t
  rcases hFieldOrDvr (B.presheaf.stalk t) hd with hF | hD
  · exfalso
    have hg := genericPoint_spec B
    have hη : genericPoint B ∈ (V : Set B) := by
      rw [hg.mem_open_set_iff V.isOpen]
      simpa using hV
    have hsp : genericPoint B ⤳ t := hg.specializes (by simp)
    have hmem : genericPoint B ∈ Set.range (B.fromSpecStalk t) := by
      rw [Scheme.range_fromSpecStalk]; exact hsp
    obtain ⟨q, hq⟩ := hmem
    have hm : IsLocalRing.maximalIdeal (B.presheaf.stalk t) = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp hF
    have hqc : q = IsLocalRing.closedPoint (B.presheaf.stalk t) := by
      apply PrimeSpectrum.ext
      change q.asIdeal = IsLocalRing.maximalIdeal _
      rw [hm]
      exact le_bot_iff.mp (hm ▸ IsLocalRing.le_maximalIdeal q.2.ne_top)
    rw [hqc, Scheme.fromSpecStalk_closedPoint] at hq
    exact ht (hq ▸ hη)
  · exact hD

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
