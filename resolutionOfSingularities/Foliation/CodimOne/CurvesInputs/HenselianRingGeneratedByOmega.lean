import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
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

theorem ev_eq_zero_of_mem_scaledParamIdeal_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) {x : H} (hx : x ∈ S.scaledParamIdeal H M) : S.residueEval x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨i, hi⟩ := h; rw [hi, ev_omega_eq_zero_of_isStdRg hS hM]
  | zero => exact ev_zero_of_isStdRg hS
  | add x y _ _ hx hy => rw [Subalgebra.coe_add, hS.residueEval_add _ (hHO x.2) _ (hHO y.2), hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, Subalgebra.coe_mul, hS.residueEval_mul _ (hHO a.2) _ (hHO x.2), hx, mul_zero]

theorem norm_ev_lt_one_of_mem_span_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.valuationRingPreimage) {G : Set H}
    (hG : ∀ a ∈ G, ‖S.residueEval a‖ < 1) {x : H} (hx : x ∈ Ideal.span G) : ‖S.residueEval x‖ < 1 := by
  have hO : H ≤ S.strictHenselization := hHO.trans (oc_le_strictHensel_of_isStdRg hS)
  induction hx using Submodule.span_induction with
  | mem x h => exact hG x h
  | zero => rw [ZeroMemClass.coe_zero, ev_zero_of_isStdRg hS, norm_zero]; exact zero_lt_one
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, hS.residueEval_add _ (hO x.2) _ (hO y.2)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, hS.residueEval_mul _ (hO a.2) _ (hO x.2), norm_mul]
    calc ‖S.residueEval a‖ * ‖S.residueEval x‖ ≤ 1 * ‖S.residueEval x‖ :=
          mul_le_mul_of_nonneg_right ((mem_Oc_iff_of_isStdRg hS).1 (hHO a.2)).2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem exists_mem_Ov_sub_mem_scaledParamIdeal_of_mem_valuationRingLiftAdjoinScaledParams_of_isStdRg (hS : S.IsStandardRings) (M : Fin S.dim → ℝ) (s : S.valuationRingLiftAdjoinScaledParams M) :
    ∃ c ∈ S.valuationRingLift, ∃ hd : (s : E) - c ∈ S.valuationRingLiftAdjoinScaledParams M, (⟨(s : E) - c, hd⟩ : S.valuationRingLiftAdjoinScaledParams M) ∈ S.scaledParamIdeal (S.valuationRingLiftAdjoinScaledParams M) M := by
  have hOv : ∀ c ∈ S.valuationRingLift, c ∈ S.valuationRingLiftAdjoinScaledParams M := fun c hc => Algebra.subset_adjoin (Or.inl hc)
  obtain ⟨s, hs⟩ := s
  induction hs using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h | ⟨i, rfl⟩
    · refine ⟨x, h, by rw [sub_self]; exact (S.valuationRingLiftAdjoinScaledParams M).zero_mem, ?_⟩
      have : (⟨x - x, by rw [sub_self]; exact (S.valuationRingLiftAdjoinScaledParams M).zero_mem⟩ : S.valuationRingLiftAdjoinScaledParams M) = 0 :=
        Subtype.ext (sub_self x)
      rw [this]; exact Ideal.zero_mem _
    · refine ⟨0, (ovSubalgebra_of_isStdRg hS).zero_mem, by rw [sub_zero]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), ?_⟩
      exact Ideal.subset_span ⟨i, sub_zero _⟩
  | algebraMap r =>
    refine ⟨algebraMap k E r, (ovSubalgebra_of_isStdRg hS).algebraMap_mem r, by rw [sub_self]; exact (S.valuationRingLiftAdjoinScaledParams M).zero_mem, ?_⟩
    have : (⟨algebraMap k E r - algebraMap k E r, by rw [sub_self]; exact (S.valuationRingLiftAdjoinScaledParams M).zero_mem⟩ : S.valuationRingLiftAdjoinScaledParams M) = 0 :=
      Subtype.ext (sub_self _)
    rw [this]; exact Ideal.zero_mem _
  | add x y hx hy ihx ihy =>
    obtain ⟨c1, hc1, hd1, h1⟩ := ihx
    obtain ⟨c2, hc2, hd2, h2⟩ := ihy
    refine ⟨c1 + c2, (ovSubalgebra_of_isStdRg hS).add_mem hc1 hc2, ?_, ?_⟩
    · have : x + y - (c1 + c2) = (x - c1) + (y - c2) := by ring
      rw [this]; exact (S.valuationRingLiftAdjoinScaledParams M).add_mem hd1 hd2
    · have : (⟨x + y - (c1 + c2), by
          have : x + y - (c1 + c2) = (x - c1) + (y - c2) := by ring
          rw [this]; exact (S.valuationRingLiftAdjoinScaledParams M).add_mem hd1 hd2⟩ : S.valuationRingLiftAdjoinScaledParams M) =
          ⟨x - c1, hd1⟩ + ⟨y - c2, hd2⟩ := Subtype.ext (by simp only [Subalgebra.coe_add]; ring)
      rw [this]; exact Ideal.add_mem _ h1 h2
  | mul x y hx hy ihx ihy =>
    obtain ⟨c1, hc1, hd1, h1⟩ := ihx
    obtain ⟨c2, hc2, hd2, h2⟩ := ihy
    have e : x * y - c1 * c2 = (x - c1) * y + c1 * (y - c2) := by ring
    have hmem : x * y - c1 * c2 ∈ S.valuationRingLiftAdjoinScaledParams M := by
      rw [e]; exact (S.valuationRingLiftAdjoinScaledParams M).add_mem ((S.valuationRingLiftAdjoinScaledParams M).mul_mem hd1 hy) ((S.valuationRingLiftAdjoinScaledParams M).mul_mem (hOv c1 hc1) hd2)
    refine ⟨c1 * c2, (ovSubalgebra_of_isStdRg hS).mul_mem hc1 hc2, hmem, ?_⟩
    have : (⟨x * y - c1 * c2, hmem⟩ : S.valuationRingLiftAdjoinScaledParams M) =
        ⟨x - c1, hd1⟩ * ⟨y, hy⟩ + ⟨c1, hOv c1 hc1⟩ * ⟨y - c2, hd2⟩ :=
      Subtype.ext (by simp only [Subalgebra.coe_add, Subalgebra.coe_mul]; ring)
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h2)

theorem mem_Pw_iff_mem_span_maximal_Ov_omega_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (s : S.valuationRingLiftAdjoinScaledParams M) :
    (s : E) ∈ S.positiveValuationSet ↔
      s ∈ Ideal.span {a : S.valuationRingLiftAdjoinScaledParams M | ((a : E) ∈ S.valuationRingLift ∧ (a : E) ∈ S.positiveValuationSet) ∨ ∃ i, (a : E) = S.scaledParam M i} := by
  have hOO := valuationRingLiftAdjoinScaledParams_le_Oc_of_isStdRg hS hM
  have hOsh : S.valuationRingLiftAdjoinScaledParams M ≤ S.strictHenselization := hOO.trans (oc_le_strictHensel_of_isStdRg hS)
  constructor
  · intro hs
    obtain ⟨c, hc, hd, hI⟩ := exists_mem_Ov_sub_mem_scaledParamIdeal_of_mem_valuationRingLiftAdjoinScaledParams_of_isStdRg hS M s
    have hev : S.residueEval ((s : E) - c) = 0 := ev_eq_zero_of_mem_scaledParamIdeal_of_isStdRg hS hM hOsh hI
    have hcO : c ∈ S.valuationRingLiftAdjoinScaledParams M := Algebra.subset_adjoin (Or.inl hc)
    have hevc : S.residueEval c = S.residueEval s := by
      rw [ev_sub_of_isStdRg hS (hOsh s.2) (hOsh hcO), sub_eq_zero] at hev; exact hev.symm
    have hs' : s = ⟨c, hcO⟩ + ⟨(s : E) - c, hd⟩ := Subtype.ext (by simp)
    rw [hs']
    refine Ideal.add_mem _ (Ideal.subset_span (Or.inl ⟨hc, ?_⟩)) ?_
    · show ‖S.residueEval c‖ < 1; rw [hevc]; exact hs
    · refine Ideal.span_mono ?_ hI
      rintro a ⟨i, hi⟩; exact Or.inr ⟨i, hi⟩
  · intro hs
    refine norm_ev_lt_one_of_mem_span_of_isStdRg hS hOO ?_ hs
    rintro a (⟨-, ha⟩ | ⟨i, hi⟩)
    · exact ha
    · rw [hi, ev_omega_eq_zero_of_isStdRg hS hM, norm_zero]; exact zero_lt_one

theorem generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.valuationRingLift ∪ Set.range (S.scaledParam M) ⊆ S.valuationRingScaledHenselization M ∧ S.valuationRingScaledHenselization M ≤ S.valuationRingPreimage ∧ IsHenselianLocalAt (S.valuationRingScaledHenselization M) S.positiveValuationSet :=
  henselizationIn_isHenselianLocalAt_of_subset_Oc_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM)

theorem valuationRingLiftAdjoinScaledParams_le_valuationRingScaledHenselization_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.valuationRingLiftAdjoinScaledParams M ≤ S.valuationRingScaledHenselization M :=
  Algebra.adjoin_le (generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).1

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
