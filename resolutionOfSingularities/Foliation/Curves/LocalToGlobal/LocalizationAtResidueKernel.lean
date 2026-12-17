import Foliation.Curves.LocalToGlobal.OmegaIdealIsKernelOfEvaluation

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem residueEval_inv_of_mem_strictHenselization (hS : S.IsStandard) {b : E} (hb : b ∈ S.strictHenselization) (h0 : S.residueEval b ≠ 0) : S.residueEval b⁻¹ = (S.residueEval b)⁻¹ := by
  have hne : b ≠ 0 := by intro e; rw [e, ev_map_zero hS] at h0; exact h0 rfl
  have e := hS.residueEval_mul _ hb _ (inv_mem_Osh_of_ev_ne_zero hS hb h0)
  rw [mul_inv_cancel₀ hne, ev_map_one hS] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem exists_div_of_mem_localizationAt (hS : S.IsStandard) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) {z : E} (hz : z ∈ localizationAt H S.residueEvalKernel) :
    ∃ a ∈ H, ∃ b ∈ H, S.residueEval b ≠ 0 ∧ z = a / b := by
  induction hz using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨a, ha, b, hb, hbP, rfl⟩ := h
    exact ⟨a, ha, b, hb, hbP, rfl⟩
  | algebraMap r =>
    refine ⟨algebraMap k E r, H.algebraMap_mem r, 1, H.one_mem, by rw [ev_map_one hS]; exact one_ne_zero, ?_⟩
    rw [div_one]
  | add x y _ _ hx hy =>
    obtain ⟨a1, ha1, b1, hb1, h1, rfl⟩ := hx
    obtain ⟨a2, ha2, b2, hb2, h2, rfl⟩ := hy
    have hb1' : b1 ≠ 0 := by intro e; rw [e, ev_map_zero hS] at h1; exact h1 rfl
    have hb2' : b2 ≠ 0 := by intro e; rw [e, ev_map_zero hS] at h2; exact h2 rfl
    refine ⟨a1 * b2 + a2 * b1, H.add_mem (H.mul_mem ha1 hb2) (H.mul_mem ha2 hb1), b1 * b2, H.mul_mem hb1 hb2,
      ?_, ?_⟩
    · rw [hS.residueEval_mul _ (hHO hb1) _ (hHO hb2)]; exact mul_ne_zero h1 h2
    · field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a1, ha1, b1, hb1, h1, rfl⟩ := hx
    obtain ⟨a2, ha2, b2, hb2, h2, rfl⟩ := hy
    refine ⟨a1 * a2, H.mul_mem ha1 ha2, b1 * b2, H.mul_mem hb1 hb2, ?_, by rw [div_mul_div_comm]⟩
    rw [hS.residueEval_mul _ (hHO hb1) _ (hHO hb2)]; exact mul_ne_zero h1 h2

theorem div_mem_localizationAt {H : Subalgebra k E} {a b : E} (ha : a ∈ H) (hb : b ∈ H) (hbP : b ∉ S.residueEvalKernel) :
    a / b ∈ localizationAt H S.residueEvalKernel := Algebra.subset_adjoin ⟨a, ha, b, hb, hbP, rfl⟩

theorem le_localizationAt (hS : S.IsStandard) (H : Subalgebra k E) : H ≤ localizationAt H S.residueEvalKernel := by
  intro a ha
  have : a / 1 ∈ localizationAt H S.residueEvalKernel := div_mem_localizationAt ha H.one_mem (by
    show ¬ S.residueEval 1 = 0; rw [ev_map_one hS]; exact one_ne_zero)
  rwa [div_one] at this

theorem localizationAt_le_Osh (hS : S.IsStandard) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) : localizationAt H S.residueEvalKernel ≤ S.strictHenselization := by
  intro z hz
  obtain ⟨a, ha, b, hb, h0, rfl⟩ := exists_div_of_mem_localizationAt hS hHO hz
  rw [div_eq_mul_inv]; exact S.strictHenselization.mul_mem (hHO ha) (inv_mem_Osh_of_ev_ne_zero hS (hHO hb) h0)

theorem inv_mem_localizationAt (hS : S.IsStandard) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) {z : E}
    (hz : z ∈ localizationAt H S.residueEvalKernel) (h0 : S.residueEval z ≠ 0) : z⁻¹ ∈ localizationAt H S.residueEvalKernel := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_of_mem_localizationAt hS hHO hz
  have ha0 : S.residueEval a ≠ 0 := by
    intro e
    rw [div_eq_mul_inv, hS.residueEval_mul _ (hHO ha) _ (inv_mem_Osh_of_ev_ne_zero hS (hHO hb) hb0), e, zero_mul] at h0
    exact h0 rfl
  rw [inv_div]; exact div_mem_localizationAt hb ha ha0

theorem liftFieldAlgClosure_subset_localizationAt_valuationRingScaledHenselization (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.liftFieldAlgClosure ⊆ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel := by
  have hC := (Ov_omega_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt hS hM).1
  intro f hf
  by_cases h1 : ‖S.residueEval f‖ ≤ 1
  · exact StrictHenselianSetting.le_localizationAt hS _ (hC (Or.inl ⟨hf, hS.residueEval_mem f hf.1, h1⟩))
  · push_neg at h1
    have h0 : S.residueEval f ≠ 0 := by intro e; rw [e, norm_zero] at h1; linarith
    have hfi : f⁻¹ ∈ S.liftFieldAlgClosure := (FTaField hS).inv_mem hf
    have hevi := residueEval_inv_of_mem_strictHenselization hS hf.1 h0
    have hOv : f⁻¹ ∈ S.valuationRingLift := by
      refine ⟨hfi, ?_, ?_⟩
      · rw [hevi]; exact (algClosureInCompletion S.residueField).inv_mem (hS.residueEval_mem f hf.1)
      · rw [hevi, norm_inv]; exact inv_le_one_of_one_le₀ h1.le
    have hne : S.residueEval f⁻¹ ≠ 0 := by rw [hevi]; exact inv_ne_zero h0
    have := StrictHenselianSetting.inv_mem_localizationAt hS ((Ov_omega_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt hS hM).2.1.trans (StrictHenselianSetting.Oc_le_Osh hS)) (StrictHenselianSetting.le_localizationAt hS _ (hC (Or.inl hOv))) hne
    rwa [inv_inv] at this

theorem n_mem_localizationAt_valuationRingScaledHenselization (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.regularParams i ∈ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel := by
  obtain ⟨hXF, -, hX0, -⟩ := StrictHenselianSetting.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow hS (hM i)
  have e : S.regularParams i = S.scaledParam M i * S.liftedMonomial (M i) := by
    unfold scaledParam; rw [div_mul_cancel₀ _ hX0]
  rw [e]
  exact (localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel).mul_mem (StrictHenselianSetting.le_localizationAt hS _ ((Ov_omega_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt hS hM).1 (Or.inr ⟨i, rfl⟩)))
    (liftFieldAlgClosure_subset_localizationAt_valuationRingScaledHenselization hS hM hXF)

theorem adjoin_coefficientFieldAndParams_le_Osh (hS : S.IsStandard) : Algebra.adjoin k S.coefficientFieldAndParams ≤ S.strictHenselization := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨i, rfl⟩)
  · exact hx.1
  · exact n_mem_Osh hS i

theorem localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_valuationRingScaledHenselization (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel := by
  have hAO : S.valuationRingScaledHenselization M ≤ S.strictHenselization := (Ov_omega_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt hS hM).2.1.trans (StrictHenselianSetting.Oc_le_Osh hS)
  have hle : Algebra.adjoin k S.coefficientFieldAndParams ≤ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨i, rfl⟩)
    · exact liftFieldAlgClosure_subset_localizationAt_valuationRingScaledHenselization hS hM hx
    · exact n_mem_localizationAt_valuationRingScaledHenselization hS hM i
  apply Algebra.adjoin_le
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  rw [div_eq_mul_inv]
  exact (localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel).mul_mem (hle ha) (StrictHenselianSetting.inv_mem_localizationAt hS hAO (hle hb) hbP)

theorem exists_ev_eq_of_mem_localizationAt_valuationRingScaledHenselization (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ∀ h ∈ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel, ∃ c ∈ localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel, S.residueEval (h - c) = 0 := by
  have hAO : S.valuationRingScaledHenselization M ≤ S.strictHenselization := (Ov_omega_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt hS hM).2.1.trans (StrictHenselianSetting.Oc_le_Osh hS)
  intro h hh
  have hhO := localizationAt_le_Osh hS hAO hh
  obtain ⟨hc, hevc⟩ := StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up hS (hS.residueEval_mem h hhO)
  refine ⟨S.residueEvalInv (S.residueEval h), StrictHenselianSetting.le_localizationAt hS _ (Algebra.subset_adjoin (Or.inl hc)), ?_⟩
  rw [StrictHenselianSetting.ev_sub_of_mem_Osh hS hhO hc.1, hevc, sub_self]

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
