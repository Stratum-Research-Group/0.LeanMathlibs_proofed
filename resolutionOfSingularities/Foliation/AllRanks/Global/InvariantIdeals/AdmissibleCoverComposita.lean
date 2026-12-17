import Foliation.AllRanks.Global.InvariantIdeals.StableEveryCoverStatements
import Foliation.AllRanks.Global.InvariantIdeals.LocalizationAwayLemmas
import Foliation.AllRanks.Global.InvariantIdeals.ReesCriterionConsequences
import Foliation.AllRanks.Global.Stages.NormalizationEtaleBaseChange

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Compat.Torification InvariantIdeals

section E

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem awayIn_awayIn_self (C : Subalgebra k E) (f : E) : awayIn (awayIn C f) f = awayIn C f :=
  le_antisymm (FieldCriterion.awayIn_le_of_le_of_inv_mem le_rfl (KummerCharts.inv_mem_awayIn C f)) (KummerCharts.le_awayIn _ f)

theorem fractionFieldIn_le_of_eq_normalizationIn {A A₁ : Subalgebra k E} {L : IntermediateField k E} (h : A₁ = normalizationIn A L) :
    fractionFieldIn A₁ ≤ L := by
  rw [h]; unfold fractionFieldIn
  rw [IntermediateField.adjoin_le_iff]
  intro x hx; exact hx.2

theorem le_cover_of_isAdmissibleCover {A A₁ : Subalgebra k E} {P : Set E} (h : IsAdmissibleCover A A₁ P) : A ≤ A₁ := by
  obtain ⟨_, L, hAL, _, hEq, _⟩ := h
  rw [hEq]; exact le_normalizationIn A L hAL

theorem fractionFieldIn_le_of_isAdmissibleCover {A A₁ : Subalgebra k E} {P : Set E} (h : IsAdmissibleCover A A₁ P) :
    fractionFieldIn A ≤ fractionFieldIn A₁ :=
  IntermediateField.adjoin.mono k _ _ (fun x hx => le_cover_of_isAdmissibleCover h hx)

theorem finiteDimensional_of_isAdmissibleCover {A A₁ : Subalgebra k E} {P : Set E} (h : IsAdmissibleCover A A₁ P) :
    FiniteDimensional (fractionFieldIn A) (IntermediateField.extendScalars (fractionFieldIn_le_of_isAdmissibleCover h)) := by
  obtain ⟨_, L, hAL, hfin, hEq, _⟩ := h
  have hle : IntermediateField.extendScalars (fractionFieldIn_le_of_isAdmissibleCover ⟨‹_›, L, hAL, hfin, hEq, ‹_›⟩) ≤
      IntermediateField.extendScalars hAL :=
    (IntermediateField.extendScalars_le_extendScalars_iff _ _).2 (fractionFieldIn_le_of_eq_normalizationIn hEq)
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

theorem isAdmissibleCover_awayIn {A A₁ : Subalgebra k E} {P : Set E} (h : IsAdmissibleCover A A₁ P) {f : E} (hfA : f ∈ A)
    (hf0 : f ≠ 0) (het : IsEtaleOver (awayIn A f) (awayIn A₁ f)) :
    IsAdmissibleCover (awayIn A f) (awayIn A₁ f) {f} := by
  obtain ⟨hA, L, hAL, hfin, hEq, _⟩ := h
  have hfr : fractionFieldIn (awayIn A f) = fractionFieldIn A := fractionFieldIn_awayIn hfA
  have hAL' : fractionFieldIn (awayIn A f) ≤ L := hfr ▸ hAL
  refine ⟨isIntegrallyClosed_awayIn hA hfA hf0, L, hAL', ?_, ?_, ?_⟩
  · have e : ∀ (F0 : IntermediateField k E) (hF : F0 = fractionFieldIn A) (h' : F0 ≤ L),
        FiniteDimensional F0 (IntermediateField.extendScalars h') := by
      intro F0 hF h'; subst hF; exact hfin
    exact e _ hfr hAL'
  · rw [normalizationIn_awayIn hAL hfA hf0, hEq]
  · intro g hg _
    rw [Set.mem_singleton_iff] at hg; subst hg
    rw [awayIn_awayIn_self, awayIn_awayIn_self]; exact het

end E

theorem admissibleCoverCompositum' : AdmissibleCoverCompositum.{u} := by
  intro k E _ _ _ _ _ _ A' A₁ A₂ P _ hPA h₁ h₂
  have hle₁ := fractionFieldIn_le_of_isAdmissibleCover h₁
  have hle₂ := fractionFieldIn_le_of_isAdmissibleCover h₂
  have hle : fractionFieldIn A' ≤ fractionFieldIn A₁ ⊔ fractionFieldIn A₂ := le_sup_of_le_left hle₁
  refine ⟨h₁.1, fractionFieldIn A₁ ⊔ fractionFieldIn A₂, hle, ?_, rfl, ?_⟩
  · have := finiteDimensional_of_isAdmissibleCover h₁
    have := finiteDimensional_of_isAdmissibleCover h₂
    have e := IntermediateField.extendScalars_sup hle₁ hle₂
    have : FiniteDimensional (fractionFieldIn A') ↥(IntermediateField.extendScalars hle₁ ⊔
        IntermediateField.extendScalars hle₂ : IntermediateField (fractionFieldIn A') E) := inferInstance
    rw [e] at this
    exact this
  · intro f hfP hf0
    have hfA : f ∈ A' := hPA hfP
    have hfA₁ : f ∈ A₁ := le_cover_of_isAdmissibleCover h₁ hfA
    have hfA₂ : f ∈ A₂ := le_cover_of_isAdmissibleCover h₂ hfA
    have het₁ : IsEtaleOver (awayIn A' f) (awayIn A₁ f) := h₁.2.choose_spec.choose_spec.2.2 f hfP hf0
    have het₂ : IsEtaleOver (awayIn A' f) (awayIn A₂ f) := h₂.2.choose_spec.choose_spec.2.2 f hfP hf0
    have hadm₂ := isAdmissibleCover_awayIn h₂ hfA hf0 het₂
    have hfB : ({f} : Set E) ⊆ awayIn A' f := by
      intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg; exact KummerCharts.le_awayIn A' g hfA
    obtain ⟨hC, _⟩ := Stages.EtaleBaseChange.isEtaleOver_normalizationIn_etaleBaseChange_of_isAdmissibleCover (awayIn A' f) (awayIn A₁ f) (awayIn A₂ f) {f} hfB hadm₂ het₁
    have htot := FieldCriterion.isEtaleOver_trans het₂ hC
    rw [fractionFieldIn_awayIn hfA₁, fractionFieldIn_awayIn hfA₂] at htot

    obtain ⟨_, L₁, hAL₁, _, hEq₁, _⟩ := h₁
    have hint : ∀ y ∈ awayIn A₁ f, IsIntegral (awayIn A' f) y := by
      intro y hy
      have hy' : y ∈ normalizationIn (awayIn A' f) L₁ := by rw [normalizationIn_awayIn hAL₁ hfA hf0, ← hEq₁]; exact hy
      exact isIntegral_of_mem_normalizationIn hy'
    rw [← normalizationIn_eq_of_isIntegral _ het₁.1 hint, normalizationIn_awayIn hle hfA hf0] at htot
    exact htot

end Foliation.AllRanks.Global.InvariantIdeals
