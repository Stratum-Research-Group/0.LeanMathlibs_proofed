import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoordinateFactorSet
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem exists_generator_of_weightedCenterIdeal_div_mem (hB : SpecLocalizationProperties vk) {O ξ R' : Subalgebra vk.integer K} (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hR' : IsLocalSubalgebra R')
    (hξ : IsLocalSubalgebra ξ) {Jset : Set K} (hJO : Jset ⊆ O) (hJu : ∃ f ∈ Jset, IsUnitIn ξ f) {r : ℕ} (x : Fin r → K)
    (hxO : ∀ i, x i ∈ O) (hxN : ∀ i, x i ∈ nonunitsIn ξ) (e : ℕ) {g : K} (hg0 : g ≠ 0)
    (hgJ : g ∈ weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O)
    (hR'g : ∀ h ∈ weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O, h / g ∈ R') :
    ∃ j ∈ Jset, IsUnitIn ξ j ∧ (∀ f ∈ Jset, f / j ∈ R') ∧ (∀ i, x i / j ^ (e + 2 * e) ∈ R') ∧
      (∀ f ∈ closureIdeal ξ O, f / j ^ (2 * e) ∈ R') ∧ IsUnitIn R' (g / j ^ (e + 2 * e + 1)) := by
  have hOξ := hOR.trans hRξ
  rw [weightedCenterIdeal_eq_span_mul_coordinateFactorSet] at hgJ hR'g
  set M := coordinateFactorSet O ξ Jset x e with hM
  set P := {f | ∃ a ∈ Jset, ∃ b ∈ M, f = a * b} with hP
  have hPg : Submodule.span R' P = Submodule.span R' {g} := by
    apply le_antisymm
    · rw [← span_span_eq_of_le hOR]
      refine Submodule.span_le.2 (fun h hh => ?_)
      exact mem_span_singleton_iff.2 ⟨h / g, hR'g h hh, by rw [div_mul_cancel₀ _ hg0]⟩
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (span_subset_span_of_le hOR hgJ))
  have hmul : Submodule.span R' Jset * Submodule.span R' M = Submodule.span R' {g} := by
    rw [Submodule.span_mul_span, ← hPg]
    congr 1
    ext z
    simp only [Set.mem_mul, hP, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  obtain ⟨a, ha0, ha⟩ := hB.princ_factor hR' hg0 hmul
  obtain ⟨j, hjJ, hj0, hj⟩ := hB.gen_of_princ (T := Jset) hR' ha0 (by unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [ha])
  have hJj : ∀ f ∈ Jset, ∃ w ∈ R', f = w * j := fun f hf =>
    mem_span_singleton_iff.1 (by rw [← hj]; exact Submodule.subset_span hf)
  have hjξ : IsUnitIn ξ j := by
    obtain ⟨f0, hf0J, hf0U⟩ := hJu
    obtain ⟨w, hw, hf0⟩ := hJj f0 hf0J
    have hw0 : w ≠ 0 := by rintro rfl; exact hf0U.2.1 (by rw [hf0, zero_mul])
    refine ⟨hOξ (hJO hjJ), hj0, ?_⟩
    have e1 : j⁻¹ = w * f0⁻¹ := by rw [hf0]; field_simp
    rw [e1]; exact ξ.mul_mem (hRξ hw) hf0U.2.2
  have hm : ∀ b ∈ M, ∃ w ∈ R', b = w * (g / j) := by
    intro b hb
    have : j * b ∈ Submodule.span R' {g} := by
      rw [← hPg]; exact Submodule.subset_span ⟨j, hjJ, b, hb, rfl⟩
    obtain ⟨w, hw, hwe⟩ := mem_span_singleton_iff.1 this
    exact ⟨w, hw, by field_simp; linear_combination hwe⟩
  have hdiv : ∀ z ∈ Submodule.span R' P, z / j ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' M := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      obtain ⟨w, hw, rfl⟩ := hJj a ha
      have e1 : w * j * b / j = w * b := by field_simp
      rw [e1]
      have := (Submodule.span R' M).smul_mem (⟨w, hw⟩ : R') (Submodule.subset_span hb)
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    | zero => rw [zero_div]; exact Submodule.zero_mem _
    | add x y _ _ a b => rw [add_div]; exact Submodule.add_mem _ a b
    | smul r z _ hz =>
      have := (Submodule.span R' M).smul_mem r hz
      rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢; rwa [mul_div_assoc]
  have hgP : g ∈ Submodule.span R' P := by rw [← span_span_eq_of_le hOR]; exact Submodule.subset_span hgJ
  have hmsp : g / j ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' M := hdiv g hgP
  have hMO : M ⊆ O := coordinateFactorSet_subset hJO hxO
  have hmR : g / j ∈ R' := span_subset_of_subset (fun z hz => hOR (hMO hz)) hmsp
  have hmQ : g / j ∈ nonUnitAddSpanSubmodule hRξ hξ (j ^ (e + 2 * e)) :=
    Submodule.span_le.2 (coordinateFactorSet_subset_nonUnitAddSpanSubmodule hOR hRξ hξ hJO hxO hxN hJj) hmsp
  obtain ⟨u, v, huv, huR, huN, hv⟩ := hmQ
  obtain ⟨w, hw, rfl⟩ := mem_span_singleton_iff.1 hv
  obtain ⟨w0, hw0, h0⟩ := hm _ (pow_mem_coordinateFactorSet (O := O) (ξ := ξ) (x := x) (e := e) hjJ)
  have hm0 : g / j ≠ 0 := div_ne_zero hg0 hj0
  have hjn : j ^ (e + 2 * e) ≠ 0 := pow_ne_zero _ hj0
  have hw00 : w0 ≠ 0 := by rintro rfl; exact hjn (by rw [h0, zero_mul])
  have hmU : IsUnitIn ξ (g / j) := by
    refine ⟨hRξ hmR, hm0, ?_⟩
    have e1 : (g / j)⁻¹ = w0 * (j ^ (e + 2 * e))⁻¹ := by rw [h0]; field_simp
    rw [e1]; exact ξ.mul_mem (hRξ hw0) (isUnitIn_inv (isUnitIn_pow hjξ _)).1
  have hz : 1 - w * w0 ∈ nonunitsIn ξ := by
    have e1 : 1 - w * w0 = (g / j)⁻¹ * u := by
      rw [eq_inv_mul_iff_mul_eq₀ hm0]; linear_combination huv + w * h0
    rw [e1]; exact mul_mem_nonunitsIn hmU.2.2 huN
  have hwwU : IsUnitIn R' (w * w0) := by
    rcases hR' (1 - w * w0) (R'.sub_mem R'.one_mem (R'.mul_mem hw hw0)) with h | h
    · exact absurd (isUnitIn_of_le hRξ h) hz.2
    · simpa using h
  have hw0U : IsUnitIn R' w0 := by
    refine ⟨hw0, hw00, ?_⟩
    have e1 : w0⁻¹ = w * (w * w0)⁻¹ := by
      have hw' : w ≠ 0 := left_ne_zero_of_mul hwwU.2.1
      field_simp
    rw [e1]; exact R'.mul_mem hw hwwU.2.2
  refine ⟨j, hjJ, hjξ, fun f hf => ?_, fun i => ?_, fun f hf => ?_, ?_⟩
  · obtain ⟨w', hw', rfl⟩ := hJj f hf
    rw [mul_div_cancel_right₀ _ hj0]; exact hw'
  · obtain ⟨wi, hwi, hxi⟩ := hm _ (apply_mem_coordinateFactorSet (O := O) (ξ := ξ) (Jset := Jset) (e := e) i)
    have e1 : x i / j ^ (e + 2 * e) = wi * w0⁻¹ := by
      rw [hxi, div_eq_iff hjn, h0]; field_simp
    rw [e1]; exact R'.mul_mem hwi hw0U.2.2
  · obtain ⟨wf, hwf, hf'⟩ := hm _ (pow_mul_mem_coordinateFactorSet (x := x) (e := e) hjJ hf)
    have e1 : f / j ^ (2 * e) = wf * w0⁻¹ := by
      have hje : j ^ e ≠ 0 := pow_ne_zero _ hj0
      have h2 : f = wf * (g / j) / j ^ e := by rw [← hf']; field_simp
      have h3 : w0 * (g / j) = j ^ (e + 2 * e) := by rw [h0]
      have h4 : j ^ (2 * e) = w0 * (g / j) / j ^ e := by rw [h3, pow_add]; field_simp
      rw [h2, h4]; field_simp
    rw [e1]; exact R'.mul_mem hwf hw0U.2.2
  · have e1 : g / j ^ (e + 2 * e + 1) = w0⁻¹ := by
      have h3 : w0 * (g / j) = j ^ (e + 2 * e) := by rw [h0]
      rw [pow_succ, ← h3]; field_simp
    rw [e1]; exact isUnitIn_inv hw0U
end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
