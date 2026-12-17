import Foliation.Curves.GlobalStep.StandardValuationFacts
import Foliation.Curves.GlobalStep.DivisorValuationFacts
import Foliation.Curves.GlobalStep.KrullDomainOfNormal
import Foliation.Compat.Algebra.HeightOneLocalization

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

theorem memOfNonnegAtPrimeDivisors : MemOfNonnegAtPrimeDivisors := by
  intro k K _ _ _ _ W hW R hRW x hx
  obtain ⟨⟨s, -, -, hchart, hWs⟩, -⟩ := hW
  have hRW' := hRW
  rw [hWs, Set.mem_iUnion₂] at hRW'
  obtain ⟨A, hAs, hRA⟩ := hRW'
  have hpt : IsPoint R := ⟨A, hchart A hAs, hRA⟩
  obtain ⟨-, -, hfrac, hN, hFR, hIC, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hpt
  have : IsNoetherianRing R.toSubring := hN
  have : IsIntegrallyClosed R.toSubring := hIC
  have hxf : x ∈ LocalToGlobal.fractionSet R.toSubring := by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hb0 (congrArg Subtype.val h), ?_⟩
    change a / b * b = a
    rw [div_mul_cancel₀ _ hb0]
  refine mem_of_mem_localizationSet_height_one R.toSubring x hxf ?_
  intro P hP hht
  let P' : Ideal R := P
  have : P'.IsPrime := hP
  have hht' : P'.height = 1 := hht
  let E := localizationAt R P'
  have hEA : E ∈ spec A := Localizations.mem_spec_trans hRA ⟨P', hP, rfl⟩
  have hEW : E ∈ W := by
    rw [hWs, Set.mem_iUnion₂]; exact ⟨A, hAs, hEA⟩
  have hEpt : IsPoint E := ValuativeCriterion.isPoint_localization hpt P'
  obtain ⟨-, -, -, -, hEFR, -, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hEpt
  have hP0 : P' ≠ ⊥ := by
    intro h; rw [← Ideal.height_eq_zero_iff_eq_bot, hht'] at h; simp at h
  have hdvr : IsDiscreteValuationRing E := ValuativeCriterion.isDiscreteValuationRing_localization_of_height_le_one hpt P' (le_of_eq hht') hP0
  have hdim : ringKrullDim E = 1 := by
    let _ : Algebra R E := (Subalgebra.inclusion (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt R P')).toRingHom.toAlgebra
    have : IsLocalization.AtPrime E P' := Localizations.isLocalizationAtPrime_localizationAt hP (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt R P')
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P' E, hht']; rfl
  have hval : ∀ y : K, y ∈ E ∨ y⁻¹ ∈ E := by
    intro y
    rcases ValuationRing.isInteger_or_isInteger E y with ⟨z, hz⟩ | ⟨z, hz⟩
    · left; rw [← hz]; exact z.2
    · right; rw [← hz]; exact z.2
  obtain ⟨ν, hν⟩ := exists_isNormalizedValuationOf_of_dvr_valuationRing E hval
  have h0 := hx E ⟨hEW, hdim⟩ (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt R P') ν hν
  have hxE : x ∈ E := by
    have : x ∈ {f : K | 0 ≤ ν f} := h0
    rw [hν.1] at this; exact this
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hP).1 hxE
  refine ⟨a, b, hb, ?_⟩
  have hb0 : (b : K) ≠ 0 := by
    intro h
    exact hb ((show b = 0 from Subtype.ext h) ▸ P'.zero_mem)
  change (a : K) / b * b = a
  rw [div_mul_cancel₀ _ hb0]

end Foliation.Curves.GlobalStep
