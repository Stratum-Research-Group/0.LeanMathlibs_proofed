import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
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

theorem norm_ev_eq_one_of_not_mem_Pw_of_isStdRg (hS : S.IsStandardRings) {b : E} (hb : b ∈ S.valuationRingPreimage) (hbP : b ∉ S.positiveValuationSet) : ‖S.residueEval b‖ = 1 :=
  le_antisymm ((mem_Oc_iff_of_isStdRg hS).1 hb).2 (not_lt.1 hbP)

theorem ne_zero_of_not_mem_Pw_of_isStdRg (hS : S.IsStandardRings) {b : E} (hbP : b ∉ S.positiveValuationSet) : b ≠ 0 := by
  intro e; apply hbP; show ‖S.residueEval b‖ < 1; rw [e, ev_zero_of_isStdRg hS, norm_zero]; exact zero_lt_one

theorem one_not_mem_Pw_of_isStdRg (hS : S.IsStandardRings) : (1 : E) ∉ S.positiveValuationSet := by
  show ¬ ‖S.residueEval 1‖ < 1; rw [ev_one_of_isStdRg hS, norm_one]; exact lt_irrefl _

theorem mul_not_mem_Pw_of_isStdRg (hS : S.IsStandardRings) {b1 b2 : E} (hb1 : b1 ∈ S.valuationRingPreimage) (hb2 : b2 ∈ S.valuationRingPreimage) (h1 : b1 ∉ S.positiveValuationSet)
    (h2 : b2 ∉ S.positiveValuationSet) : b1 * b2 ∉ S.positiveValuationSet := by
  intro h
  have h' : ‖S.residueEval (b1 * b2)‖ < 1 := h
  rw [hS.residueEval_mul _ (oc_le_strictHensel_of_isStdRg hS hb1) _ (oc_le_strictHensel_of_isStdRg hS hb2), norm_mul, norm_ev_eq_one_of_not_mem_Pw_of_isStdRg hS hb1 h1,
    norm_ev_eq_one_of_not_mem_Pw_of_isStdRg hS hb2 h2, one_mul] at h'
  exact lt_irrefl _ h'

def localizationAtPw_of_isStdRg (hS : S.IsStandardRings) (B0 : Subalgebra k E) (hB0 : B0 ≤ S.valuationRingPreimage) : Subalgebra k E where
  carrier := {z | ∃ a ∈ B0, ∃ b ∈ B0, b ∉ S.positiveValuationSet ∧ z = a / b}
  mul_mem' {x y} hx hy := by
    obtain ⟨a1, ha1, b1, hb1, h1, rfl⟩ := hx
    obtain ⟨a2, ha2, b2, hb2, h2, rfl⟩ := hy
    exact ⟨a1 * a2, B0.mul_mem ha1 ha2, b1 * b2, B0.mul_mem hb1 hb2,
      mul_not_mem_Pw_of_isStdRg hS (hB0 hb1) (hB0 hb2) h1 h2, by rw [div_mul_div_comm]⟩
  add_mem' {x y} hx hy := by
    obtain ⟨a1, ha1, b1, hb1, h1, rfl⟩ := hx
    obtain ⟨a2, ha2, b2, hb2, h2, rfl⟩ := hy
    refine ⟨a1 * b2 + a2 * b1, B0.add_mem (B0.mul_mem ha1 hb2) (B0.mul_mem ha2 hb1), b1 * b2, B0.mul_mem hb1 hb2,
      mul_not_mem_Pw_of_isStdRg hS (hB0 hb1) (hB0 hb2) h1 h2, ?_⟩
    have := ne_zero_of_not_mem_Pw_of_isStdRg hS h1
    have := ne_zero_of_not_mem_Pw_of_isStdRg hS h2
    field_simp
  algebraMap_mem' r := ⟨algebraMap k E r, B0.algebraMap_mem r, 1, B0.one_mem, one_not_mem_Pw_of_isStdRg hS, by rw [div_one]⟩

theorem le_localizationAtPw_of_isStdRg (hS : S.IsStandardRings) {B0 : Subalgebra k E} (hB0 : B0 ≤ S.valuationRingPreimage) : B0 ≤ localizationAtPw_of_isStdRg hS B0 hB0 :=
  fun a ha => ⟨a, ha, 1, B0.one_mem, one_not_mem_Pw_of_isStdRg hS, by rw [div_one]⟩

theorem adjoin_le_Oc_of_subset_of_isStdRg (hS : S.IsStandardRings) {C : Set E} (hC : C ⊆ S.valuationRingPreimage) : Algebra.adjoin k C ≤ S.valuationRingPreimage :=
  Algebra.adjoin_le hC

theorem localizationAtPw_adjoin_le_henselizationIn_of_isStdRg (hS : S.IsStandardRings) {C : Set E} (hC : C ⊆ S.valuationRingPreimage) :
    localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) (adjoin_le_Oc_of_subset_of_isStdRg hS hC) ≤ henselizationIn S.strictHenselization S.positiveValuationSet C := by
  obtain ⟨hCA, hAO, hAH⟩ := henselizationIn_isHenselianLocalAt_of_subset_Oc_of_isStdRg hS hC
  have hAD := isLocalInNormBall_of_isHenselianLocalAt_of_isStdRg hS (hAO.trans (oc_le_strictHensel_of_isStdRg hS)) hAH
  have hB0A : Algebra.adjoin k C ≤ henselizationIn S.strictHenselization S.positiveValuationSet C := Algebra.adjoin_le hCA
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  rw [div_eq_mul_inv]
  exact (henselizationIn S.strictHenselization S.positiveValuationSet C).mul_mem (hB0A ha)
    (hAD.2 b (hB0A hb) (norm_ev_eq_one_of_not_mem_Pw_of_isStdRg hS (adjoin_le_Oc_of_subset_of_isStdRg hS hC hb) hbP))

theorem localizationAtPw_le_Oc_of_isStdRg (hS : S.IsStandardRings) {B0 : Subalgebra k E} (hB0 : B0 ≤ S.valuationRingPreimage) : localizationAtPw_of_isStdRg hS B0 hB0 ≤ S.valuationRingPreimage := by
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  rw [div_eq_mul_inv]
  exact S.valuationRingPreimage.mul_mem (hB0 ha) ((isLocalInNormBall_Oc_of_isStdRg hS).2 b (hB0 hb) (norm_ev_eq_one_of_not_mem_Pw_of_isStdRg hS (hB0 hb) hbP))

theorem isLocalInNormBall_localizationAtPw_of_isStdRg (hS : S.IsStandardRings) {B0 : Subalgebra k E} (hB0 : B0 ≤ S.valuationRingPreimage) : IsLocalInNormBall S (localizationAtPw_of_isStdRg hS B0 hB0) := by
  have hO : B0 ≤ S.strictHenselization := hB0.trans (oc_le_strictHensel_of_isStdRg hS)
  refine ⟨localizationAtPw_le_Oc_of_isStdRg hS hB0, fun z hz h1 => ?_⟩
  obtain ⟨a, ha, b, hb, hbP, rfl⟩ := hz
  have hb1 := norm_ev_eq_one_of_not_mem_Pw_of_isStdRg hS (hB0 hb) hbP
  have hb0 : S.residueEval b ≠ 0 := by intro e; rw [e, norm_zero] at hb1; exact zero_ne_one hb1
  have haP : a ∉ S.positiveValuationSet := by
    intro h
    have h' : ‖S.residueEval a‖ < 1 := h
    rw [div_eq_mul_inv, hS.residueEval_mul _ (hO ha) _ (inv_mem_strictHensel_of_isStdRg hS (hO hb) hb0), ev_inv_of_mem_Osh_of_isStdRg hS (hO hb) hb0, norm_mul,
      norm_inv, hb1, inv_one, mul_one] at h1
    rw [h1] at h'; exact lt_irrefl _ h'
  rw [inv_div]
  exact ⟨b, hb, a, ha, haP, rfl⟩

def notMemPwSubmonoid_of_isStdRg (hS : S.IsStandardRings) {B0 : Subalgebra k E} (hB0 : B0 ≤ S.valuationRingPreimage) : Submonoid B0 where
  carrier := {b | (b : E) ∉ S.positiveValuationSet}
  mul_mem' {b1 b2} h1 h2 := mul_not_mem_Pw_of_isStdRg hS (hB0 b1.2) (hB0 b2.2) h1 h2
  one_mem' := one_not_mem_Pw_of_isStdRg hS

def toLocalizationAtPw_of_isStdRg (hS : S.IsStandardRings) {B0 : Subalgebra k E} (hB0 : B0 ≤ S.valuationRingPreimage) : B0 →+* localizationAtPw_of_isStdRg hS B0 hB0 where
  toFun x := ⟨x, le_localizationAtPw_of_isStdRg hS hB0 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_toLocalizationAtPw_of_isStdRg (hS : S.IsStandardRings) {B0 : Subalgebra k E} (hB0 : B0 ≤ S.valuationRingPreimage) (x : B0) :
    ((toLocalizationAtPw_of_isStdRg hS hB0 x : localizationAtPw_of_isStdRg hS B0 hB0) : E) = x := rfl

theorem isLocalization_localizationAtPw_of_isStdRg (hS : S.IsStandardRings) {B0 : Subalgebra k E} (hB0 : B0 ≤ S.valuationRingPreimage) :
    @IsLocalization _ _ (notMemPwSubmonoid_of_isStdRg hS hB0) (localizationAtPw_of_isStdRg hS B0 hB0) _ (toLocalizationAtPw_of_isStdRg hS hB0).toAlgebra := by
  letI := (toLocalizationAtPw_of_isStdRg hS hB0).toAlgebra
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · have hy : ((y : B0) : E) ∉ S.positiveValuationSet := y.2
    have hy0 := ne_zero_of_not_mem_Pw_of_isStdRg hS hy
    have hinv : ((y : B0) : E)⁻¹ ∈ localizationAtPw_of_isStdRg hS B0 hB0 :=
      ⟨1, B0.one_mem, _, (y : B0).2, hy, by rw [one_div]⟩
    have e1 : algebraMap B0 (localizationAtPw_of_isStdRg hS B0 hB0) (y : B0) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
    exact ⟨⟨_, _, e1, by rw [mul_comm]; exact e1⟩, rfl⟩
  · obtain ⟨a, ha, b, hb, hbP, hz⟩ := z.2
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hbP⟩), Subtype.ext ?_⟩
    show (z : E) * b = a
    rw [hz, div_mul_cancel₀ _ (ne_zero_of_not_mem_Pw_of_isStdRg hS hbP)]
  · refine ⟨1, ?_⟩
    have h' : (x : E) = (y : E) := congrArg (fun z : localizationAtPw_of_isStdRg hS B0 hB0 => (z : E)) h
    have : x = y := Subtype.ext h'
    rw [this]

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
