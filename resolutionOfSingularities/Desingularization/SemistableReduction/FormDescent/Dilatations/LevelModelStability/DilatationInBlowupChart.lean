import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BlowupLocalization
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
noncomputable section
open scoped BigOperators
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.LevelIdeals.BlowupCharts
section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def DilatationLiesInBlowupChart (K : Type u) [Field K] [Algebra k K] : Prop := ∀ (O A T : Subalgebra vk.integer K) (S : Set K) (g j : K) (d : ℕ),
  O ≤ A → S.Finite → S ⊆ A → 0 < d → g ≠ 0 → j ≠ 0 →
  (∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin vk.integer ((A : Set K) ∪
    (fun f => f / a ^ d) '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) →
  (∀ h ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K), g * h ∈ O) →
  j / g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) → IsLocalSubalgebra T →
  IsLocalizationOf (Algebra.adjoin vk.integer ((O : Set K) ∪ (fun h => g * h / j) ''
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) T →
  ∃ a ∈ S, a ≠ 0 ∧ T ∈ spec (normalizedBlowupChart A S a) ∧ IsUnitIn T (g * a ^ d / j)
end

theorem dilatationLiesInBlowupChart_of_integralClosureProperties {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk)
    (hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) : DilatationLiesInBlowupChart vk K := by
  intro O A T S g j d hOA hS hSA hd hg hj hN hgO hjI hTloc hT
  set Ic := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) with hIc
  have hD0T := hT.1
  have hgen : ∀ h ∈ Ic, g * h / j ∈ T := fun h hh => hD0T (Algebra.subset_adjoin (Or.inr ⟨h, hh, rfl⟩))
  have hAIc : ∀ α ∈ A, ∀ h ∈ Ic, α * h ∈ Ic := fun α hα h hh => by
    rw [hIc, ← hI.span.1]
    exact Submodule.smul_mem _ (⟨α, hα⟩ : A) (Submodule.subset_span hh)
  have hAT : A ≤ T := fun α hα => by
    have := hgen _ (hAIc α hα _ hjI)
    rwa [show g * (α * (j / g)) / j = α by field_simp] at this
  have hSd : ∀ a ∈ S, a ^ d ∈ Ic := fun a ha =>
    hI.span.2.2.1 (Submodule.subset_span (PowerMultipliers.pow_mem_span_pow (A := A) ha d))
  have hex : ∃ a ∈ S, a ≠ 0 ∧ IsUnitIn T (g * a ^ d / j) := by
    by_contra hne
    push Not at hne
    obtain ⟨V, hV, hVT⟩ := hB.val_ex hTloc
    have hAV : A ≤ V := le_trans hAT hVT.1
    have hjV := (hI.val.mp hjI) V hV hAV
    rcases S.eq_empty_or_nonempty with hSe | hSn
    · obtain ⟨y, -, hy⟩ := PowerMultipliers.exists_eq_pow_mul_of_mem_span_pow (b := 0) hAV (fun s hs => by rw [hSe] at hs; exact hs.elim) d hjV
      rw [zero_pow hd.ne', zero_mul] at hy
      exact div_ne_zero hj hg hy
    · obtain ⟨g0, hg0S, hsp⟩ := (hB.val hV).2.2 S hS hSn
      have hS' : ∀ s ∈ S, ∃ y ∈ V, s = g0 * y := fun s hs => by
        have h1 : s ∈ span V {g0} := hsp ▸ Submodule.subset_span hs
        obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp h1
        exact ⟨y, y.2, by rw [← hy, Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
      obtain ⟨y, hyV, hy⟩ := PowerMultipliers.exists_eq_pow_mul_of_mem_span_pow hAV hS' d hjV
      have hg0 : g0 ≠ 0 := by
        rintro rfl
        rw [zero_pow hd.ne', zero_mul] at hy
        exact div_ne_zero hj hg hy
      have huT : g * g0 ^ d / j ∈ T := hgen _ (hSd g0 hg0S)
      have hnu : g * g0 ^ d / j ∈ nonunitsIn T := ⟨huT, hne g0 hg0S hg0⟩
      have hnuV := hVT.2 hnu
      apply hnuV.2
      refine ⟨hVT.1 huT, div_ne_zero (mul_ne_zero hg (pow_ne_zero _ hg0)) hj, ?_⟩
      have : (g * g0 ^ d / j)⁻¹ = y := by
        rw [inv_div, eq_comm, eq_div_iff (mul_ne_zero hg (pow_ne_zero _ hg0))]
        rw [div_eq_iff hg] at hy
        rw [hy]; ring
      rw [this]; exact hyV
  obtain ⟨a, ha, ha0, hu⟩ := hex
  refine ⟨a, ha, ha0, ?_, hu⟩
  set v := j / g / a ^ d with hv
  have hvu : v = (g * a ^ d / j)⁻¹ := by rw [hv, inv_div]; field_simp
  have hvT : IsUnitIn T v := ⟨by rw [hvu]; exact hu.2.2, by rw [hvu]; exact inv_ne_zero hu.2.1,
    by rw [hvu, inv_inv]; exact hu.1⟩
  rw [hB.spec_iff, hN a ha ha0]
  set Bd := Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / a ^ d) '' Ic) with hBd
  have hvB : v ∈ Bd := Algebra.subset_adjoin (Or.inr ⟨j / g, hjI, rfl⟩)
  have hBT : Bd ≤ T := Algebra.adjoin_le (by
    rintro x (hx | ⟨h, hh, rfl⟩)
    · exact hAT hx
    · have := T.mul_mem (hgen h hh) hvT.1
      show h / a ^ d ∈ T
      convert this using 1
      rw [hv]; field_simp)
  have hD0 : Algebra.adjoin vk.integer ((O : Set K) ∪ (fun h => g * h / j) '' Ic) ≤ PowerMultipliers.saturationByPowers Bd v hvB :=
    Algebra.adjoin_le (by
      rintro x (hx | ⟨h, hh, rfl⟩)
      · exact ⟨0, by rw [pow_zero, mul_one]; exact Algebra.subset_adjoin (Or.inl (hOA hx))⟩
      · refine ⟨1, ?_⟩
        have : h / a ^ d ∈ Bd := Algebra.subset_adjoin (Or.inr ⟨h, hh, rfl⟩)
        convert this using 1
        rw [hv]; field_simp)
  refine ⟨hTloc, hBT, fun x hx => ?_⟩
  obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hT.2 x hx
  obtain ⟨m, hm⟩ := hD0 hp
  obtain ⟨m', hm'⟩ := hD0 hq
  refine ⟨p * v ^ (m + m'), ?_, q * v ^ (m + m'), ?_, PowerMultipliers.isUnitIn_mul hqU (PowerMultipliers.isUnitIn_pow hvT _), ?_⟩
  · rw [pow_add, ← mul_assoc]; exact Bd.mul_mem hm (Bd.pow_mem hvB _)
  · rw [pow_add, mul_comm (v ^ m), ← mul_assoc]; exact Bd.mul_mem hm' (Bd.pow_mem hvB _)
  · rw [mul_div_mul_right _ _ (pow_ne_zero _ hvT.2.1)]

end Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart
