import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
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

theorem up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  have h : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a := by
    obtain ⟨b, hb, he⟩ := ev_surjOn_liftFieldAlgClosure_Ka_of_isStdRg hS a ha; exact ⟨b, hb, he⟩
  unfold residueEvalInv
  rw [dif_pos h]
  exact h.choose_spec

theorem X_mem_liftFieldAlgClosure_ev_X_ne_zero_inv_mem_Osh_of_isStdRg (hS : S.IsStandardRings) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial γ ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.liftedMonomial γ) = S.frame.valuePow γ ∧ S.liftedMonomial γ ≠ 0 ∧ (S.liftedMonomial γ)⁻¹ ∈ S.strictHenselization := by
  obtain ⟨h1, h2⟩ := up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS ((isMonomialFrame_of_isStdRg hS).valuePow_mem γ hγ)
  have hne : S.residueEval (S.liftedMonomial γ) ≠ 0 := by rw [liftedMonomial, h2]; exact (isMonomialFrame_of_isStdRg hS).valuePow_ne_zero γ hγ
  refine ⟨h1, h2, ?_, inv_mem_strictHensel_of_isStdRg hS h1.1 hne⟩
  intro h0; rw [h0, ev_zero_of_isStdRg hS] at hne; exact hne rfl

theorem ev_n_eq_zero_of_isStdRg (hS : S.IsStandardRings) (i : Fin S.dim) : S.residueEval (S.regularParams i) = 0 := by
  obtain ⟨hreg, hspan, -⟩ := hS.kummerNormalization_regular
  have hmem : (⟨S.regularParams i, hS.regularParams_mem i⟩ : S.kummerNormalization) ∈ @maximalIdeal S.kummerNormalization _ hreg.toIsLocalRing := by
    rw [← hspan]; exact Ideal.subset_span ⟨i, rfl⟩
  have hnu : ¬ IsUnit (⟨S.regularParams i, hS.regularParams_mem i⟩ : S.kummerNormalization) :=
    (@mem_maximalIdeal S.kummerNormalization _ hreg.toIsLocalRing _).1 hmem
  obtain ⟨hle, hloc, -⟩ := hS.strictHenselization_indEtale
  have hnu' : ¬ IsUnit (Subalgebra.inclusion hle ⟨S.regularParams i, hS.regularParams_mem i⟩ : S.strictHenselization) :=
    fun hu => hnu (hloc.map_nonunit _ hu)
  obtain ⟨inst, hmax⟩ := hS.strictHenselization_henselian
  have := (hmax _).1 ((@mem_maximalIdeal S.strictHenselization _ inst.toIsLocalRing _).2 hnu')
  exact this

theorem n_mem_Osh_of_isStdRg (hS : S.IsStandardRings) (i : Fin S.dim) : S.regularParams i ∈ S.strictHenselization := hS.kummerNormalization_le (hS.regularParams_mem i)

theorem omega_mem_Osh_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.scaledParam M i ∈ S.strictHenselization := by
  unfold scaledParam
  rw [div_eq_mul_inv]
  exact S.strictHenselization.mul_mem (n_mem_Osh_of_isStdRg hS i) (X_mem_liftFieldAlgClosure_ev_X_ne_zero_inv_mem_Osh_of_isStdRg hS (hM i)).2.2.2

theorem ev_omega_eq_zero_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.residueEval (S.scaledParam M i) = 0 := by
  unfold scaledParam
  rw [div_eq_mul_inv, hS.residueEval_mul _ (n_mem_Osh_of_isStdRg hS i) _ (X_mem_liftFieldAlgClosure_ev_X_ne_zero_inv_mem_Osh_of_isStdRg hS (hM i)).2.2.2, ev_n_eq_zero_of_isStdRg hS, zero_mul]

theorem omega_mem_Oc_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.scaledParam M i ∈ S.valuationRingPreimage :=
  (mem_Oc_iff_of_isStdRg hS).2 ⟨omega_mem_Osh_of_isStdRg hS hM i, by rw [ev_omega_eq_zero_of_isStdRg hS hM, norm_zero]; exact zero_le_one⟩

noncomputable def ovSubalgebra_of_isStdRg (hS : S.IsStandardRings) : Subalgebra k E where
  carrier := S.valuationRingLift
  mul_mem' {a b} ha hb := by
    refine ⟨(FTaField_of_isStdRg hS).mul_mem ha.1 hb.1, ?_⟩
    rw [hS.residueEval_mul _ ha.1.1 _ hb.1.1]
    exact ⟨(algClosureInCompletion S.residueField).mul_mem ha.2.1 hb.2.1, by rw [norm_mul]; exact mul_le_one₀ ha.2.2 (norm_nonneg _) hb.2.2⟩
  add_mem' {a b} ha hb := by
    refine ⟨(FTaField_of_isStdRg hS).add_mem ha.1 hb.1, ?_⟩
    rw [hS.residueEval_add _ ha.1.1 _ hb.1.1]
    exact ⟨(algClosureInCompletion S.residueField).add_mem ha.2.1 hb.2.1,
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2.2 hb.2.2)⟩
  algebraMap_mem' c := by
    refine ⟨(FTaField_of_isStdRg hS).algebraMap_mem c, ?_⟩
    rw [hS.residueEval_algebraMap c]
    exact ⟨(algClosureInCompletion S.residueField).algebraMap_mem c, norm_algebraMap_le_one_of_isStdRg hS c⟩

theorem mem_ovSubalgebra_of_isStdRg (hS : S.IsStandardRings) {h : E} : h ∈ ovSubalgebra_of_isStdRg hS ↔ h ∈ S.valuationRingLift := Iff.rfl

theorem Ov_subset_Oc_of_isStdRg (hS : S.IsStandardRings) : S.valuationRingLift ⊆ S.valuationRingPreimage := fun _ h => (mem_Oc_iff_of_isStdRg hS).2 ⟨h.1.1, h.2.2⟩

theorem Ov_subset_liftFieldAlgClosure_ringPart (S : StrictHenselianSetting k Ω E) : S.valuationRingLift ⊆ S.liftFieldAlgClosure := fun _ h => h.1

theorem inv_mem_Ov_of_norm_ev_eq_one_of_isStdRg (hS : S.IsStandardRings) {c : E} (hc : c ∈ S.valuationRingLift) (h1 : ‖S.residueEval c‖ = 1) : c⁻¹ ∈ S.valuationRingLift := by
  have h0 : S.residueEval c ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
  have hne : c ≠ 0 := by intro e; rw [e, ev_zero_of_isStdRg hS] at h0; exact h0 rfl
  have hi : c⁻¹ ∈ S.liftFieldAlgClosure := (FTaField_of_isStdRg hS).inv_mem hc.1
  have e := hS.residueEval_mul _ hc.1.1 _ hi.1
  rw [mul_inv_cancel₀ hne, ev_one_of_isStdRg hS] at e
  have hev : S.residueEval c⁻¹ = (S.residueEval c)⁻¹ := (eq_inv_of_mul_eq_one_right e.symm)
  refine ⟨hi, ?_, ?_⟩
  · rw [hev]; exact (algClosureInCompletion S.residueField).inv_mem hc.2.1
  · rw [hev, norm_inv, h1, inv_one]

theorem valuationRingLiftAdjoinScaledParams_le_Oc_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.valuationRingLiftAdjoinScaledParams M ≤ S.valuationRingPreimage := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨i, rfl⟩)
  · exact Ov_subset_Oc_of_isStdRg hS hx
  · exact omega_mem_Oc_of_isStdRg hS hM i

theorem Ov_union_range_omega_subset_Oc_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.valuationRingLift ∪ Set.range (S.scaledParam M) ⊆ S.valuationRingPreimage := by
  rintro x (hx | ⟨i, rfl⟩)
  · exact Ov_subset_Oc_of_isStdRg hS hx
  · exact omega_mem_Oc_of_isStdRg hS hM i

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
