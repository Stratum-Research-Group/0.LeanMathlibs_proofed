import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem exists_root_of_isHenselianLocalAt_of_isStdRg (hS : S.IsStandardRings) {I H : Subalgebra k E} (hIH : I ≤ H) (hHO : H ≤ S.strictHenselization)
    (hH : IsHenselianLocalAt H S.positiveValuationSet) (f : Polynomial I) (hf : f.Monic) (a0 : I)
    (h1 : ‖S.residueEval ((f.eval a0 : I) : E)‖ < 1) (h2 : ‖S.residueEval ((f.derivative.eval a0 : I) : E)‖ = 1) :
    ∃ a ∈ H, aeval a f = 0 ∧ ‖S.residueEval (a - a0)‖ < 1 := by
  obtain ⟨inst, hmax⟩ := hH
  set fH := f.map (Subalgebra.inclusion hIH : I →+* H) with hfH
  have hfHm : fH.Monic := hf.map _
  set b0 : H := Subalgebra.inclusion hIH a0 with hb0
  have hb0E : (b0 : E) = a0 := rfl
  have e1 : ((fH.eval b0 : H) : E) = ((f.eval a0 : I) : E) := by
    rw [coe_eval_map_inclusion_eq_aeval', coe_eval_eq_aeval', hb0E]
  have e2 : ((fH.derivative.eval b0 : H) : E) = ((f.derivative.eval a0 : I) : E) := by
    rw [hfH, derivative_map, coe_eval_map_inclusion_eq_aeval', coe_eval_eq_aeval', hb0E]
  have hmem : fH.eval b0 ∈ @maximalIdeal H _ inst.toIsLocalRing := by
    apply (hmax _).2
    show ‖S.residueEval _‖ < 1
    rw [e1]; exact h1
  have hunit : IsUnit (fH.derivative.eval b0) := by
    by_contra hc
    have := (hmax _).1 ((@mem_maximalIdeal H _ inst.toIsLocalRing _).2 hc)
    have h' : ‖S.residueEval ((fH.derivative.eval b0 : H) : E)‖ < 1 := this
    rw [e2, h2] at h'
    exact lt_irrefl _ h'
  obtain ⟨a, ha, hsub⟩ := @HenselianLocalRing.is_henselian H _ inst fH hfHm b0 hmem hunit
  refine ⟨a, a.2, ?_, ?_⟩
  · rw [← coe_eval_map_inclusion_eq_aeval' hIH f a, ha.eq_zero, ZeroMemClass.coe_zero]
  · have : ‖S.residueEval (((a - b0 : H)) : E)‖ < 1 := (hmax _).1 hsub
    rwa [Subalgebra.coe_sub, hb0E] at this

theorem henselizationIn_isHenselianLocalAt_of_subset_Oc_of_isStdRg (hS : S.IsStandardRings) {C : Set E} (hC : C ⊆ S.valuationRingPreimage) :
    C ⊆ henselizationIn S.strictHenselization S.positiveValuationSet C ∧ henselizationIn S.strictHenselization S.positiveValuationSet C ≤ S.valuationRingPreimage ∧ IsHenselianLocalAt (henselizationIn S.strictHenselization S.positiveValuationSet C) S.positiveValuationSet := by
  have hOcF : S.valuationRingPreimage ∈ {H : Subalgebra k E | H ≤ S.strictHenselization ∧ C ⊆ H ∧ IsHenselianLocalAt H S.positiveValuationSet} :=
    ⟨oc_le_strictHensel_of_isStdRg hS, hC, isHenselianLocalAt_Oc_Pw_of_isStdRg hS⟩
  have hCI : C ⊆ henselizationIn S.strictHenselization S.positiveValuationSet C := fun x hx =>
    Algebra.mem_sInf.2 (fun H hH => hH.2.1 hx)
  have hIO : henselizationIn S.strictHenselization S.positiveValuationSet C ≤ S.valuationRingPreimage := sInf_le hOcF
  refine ⟨hCI, hIO, isHenselianLocalAt_of_isLocalInNormBall_of_isStdRg hS ⟨hIO, ?_⟩ ?_⟩
  · intro h hh h1
    refine Algebra.mem_sInf.2 (fun H hH => ?_)
    exact (isLocalInNormBall_of_isHenselianLocalAt_of_isStdRg hS hH.1 hH.2.2).2 h (Algebra.mem_sInf.1 hh H hH) h1
  · intro f hf a0 h1 h2
    obtain ⟨aO, haO, hrO, hsO⟩ := exists_root_of_isHenselianLocalAt_of_isStdRg hS hIO (oc_le_strictHensel_of_isStdRg hS) (isHenselianLocalAt_Oc_Pw_of_isStdRg hS) f hf a0 h1 h2
    set fO := f.map (Subalgebra.inclusion hIO : _ →+* S.valuationRingPreimage) with hfO
    set a0O : S.valuationRingPreimage := Subalgebra.inclusion hIO a0 with ha0O
    have hrootO : ∀ a (ha : a ∈ S.valuationRingPreimage), aeval a f = 0 → fO.IsRoot ⟨a, ha⟩ := by
      intro a ha hr
      apply Subtype.ext
      rw [coe_eval_map_inclusion_eq_aeval', ZeroMemClass.coe_zero]; exact hr
    have hdO : ‖S.residueEval ((fO.derivative.eval a0O : S.valuationRingPreimage) : E)‖ = 1 := by
      rw [hfO, derivative_map, coe_eval_map_inclusion_eq_aeval']
      show ‖S.residueEval (aeval ((a0 : henselizationIn S.strictHenselization S.positiveValuationSet C) : E) (derivative f))‖ = 1
      rw [← coe_eval_eq_aeval']; exact h2
    have hmemI : aO ∈ henselizationIn S.strictHenselization S.positiveValuationSet C := by
      refine Algebra.mem_sInf.2 (fun H hH => ?_)
      have hIH : henselizationIn S.strictHenselization S.positiveValuationSet C ≤ H := sInf_le hH
      obtain ⟨aH, haH, hrH, hsH⟩ := exists_root_of_isHenselianLocalAt_of_isStdRg hS hIH hH.1 hH.2.2 f hf a0 h1 h2
      have haHO : aH ∈ S.valuationRingPreimage := le_Oc_of_isHenselianLocalAt_of_isStdRg hS hH.1 hH.2.2 haH
      have := hensel_root_unique_Oc_of_isStdRg hS (f := fO) (a0 := a0O) (hrootO aO haO hrO) (hrootO aH haHO hrH)
        hsO hsH hdO
      have hE : aO = aH := congrArg Subtype.val this
      rw [hE]; exact haH
    refine ⟨⟨aO, hmemI⟩, ?_, hsO⟩
    apply Subtype.ext
    rw [coe_eval_eq_aeval', ZeroMemClass.coe_zero]; exact hrO

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
