import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SpanNonunitsPowers
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {A ξ : Subalgebra vk.integer K}

def interNonUnitsDivSubmodule (hAξ : A ≤ ξ) (hξ : IsLocalSubalgebra ξ) (SM : Set K) (x : K) : Submodule A K where
  carrier := {f | f ∈ Submodule.span A SM ∧ f / x ∈ nonunitsIn ξ}
  add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by rw [add_div]; exact add_mem_nonunitsIn hξ ha.2 hb.2⟩
  zero_mem' := ⟨Submodule.zero_mem _, by rw [zero_div]; exact zero_mem_nonunitsIn _⟩
  smul_mem' := fun r f hf => ⟨Submodule.smul_mem _ _ hf.1, by
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact mul_mem_nonunitsIn hξ (hAξ r.2) hf.2⟩

theorem exists_span_pow_add_mul_mem_closureIdeal_of_chart [IsNoetherianRing A] (hAξ : A ≤ ξ) (hξ : IsLocalSubalgebra ξ) {SJ SM : Set K} (hSJ : SJ ⊆ A) (hSM : SM ⊆ A) (hSMf : SM.Finite) {x : K}
    (kill : ∀ R ∈ spec A, R ≤ ξ → (1 : K) ∈ Submodule.span R SJ → ∀ f ∈ Submodule.span R SM, f / x ∈ nonunitsIn ξ → f ∈ Submodule.span R {y | ∃ i ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R, ∃ m ∈ Submodule.span R SM, y = i * m}) :
    ∃ c : ℕ, ∀ c' ≥ c, ∀ R ∈ spec A, R ≤ ξ → ∀ n : ℕ, ∀ f ∈ ((Submodule.span R SJ) ^ (n + c') * Submodule.span R SM : Submodule R K), f / x ∈ nonunitsIn ξ →
      f ∈ ((Submodule.span R SJ) ^ n * Submodule.span R {y | ∃ i ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R, ∃ m ∈ Submodule.span R SM, y = i * m} : Submodule R K) := by
  obtain ⟨e₂, he₂⟩ := exists_pow_mul_le_span_nonunits_mul_of_forall_spec hAξ hξ hSJ hSM hSMf kill (interNonUnitsDivSubmodule hAξ hξ SM x) (fun f hf => hf)
  have h𝔧 : ∀ y ∈ Submodule.span A SJ, ∃ a : A, algebraMap A K a = y := fun y hy => ⟨⟨y, mem_subalgebra_of_mem_span_of_subset hSJ hy⟩, rfl⟩
  obtain ⟨k, hk⟩ := exists_pow_add_mul_inf_le_pow_mul (𝔪 := Submodule.span A SM) (𝔫 := interNonUnitsDivSubmodule hAξ hξ SM x) h𝔧 (Submodule.fg_span hSMf)
  refine ⟨k + e₂, fun c' hc' R hR hRξ n f hf hfx => ?_⟩
  have hAR : A ≤ R := le_of_mem_spec hR
  have hP : (Submodule.span A SJ : Submodule A K) ≤ 1 := span_le_one_of_subset hSJ
  rw [← span_coe_span hAR SJ, ← span_coe_pow hAR, ← span_coe_span hAR SM, ← span_coe_mul hAR] at hf
  obtain ⟨b, hbA, hbu, hbf⟩ := (mem_span_iff_of_isLocalizationOf (mem_spec_iff.1 hR).2).1 hf
  rw [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, Submodule.span_eq] at hbf
  have hbn : b * f ∈ interNonUnitsDivSubmodule hAξ hξ SM x := by
    refine ⟨?_, ?_⟩
    · have := pow_add_mul_le_pow_mul (Q := Submodule.span A SM) hP 0 (n + c') (by rwa [zero_add])
      rwa [pow_zero, one_mul] at this
    · rw [mul_div_assoc]; exact mul_mem_nonunitsIn hξ (hAξ hbA) hfx
  have e1 : n + (c' - k - e₂) + e₂ + k = n + c' := by omega
  have h1 := hk (n + (c' - k - e₂) + e₂) ⟨by rw [e1]; exact hbf, hbn⟩
  set G : Set K := {y | ∃ i ∈ A, i ∈ nonunitsIn ξ ∧ ∃ m ∈ SM, y = i * m}
  have h2 : b * f ∈ (Submodule.span A SJ) ^ n * Submodule.span A G := by
    rw [pow_add, mul_assoc] at h1
    have h3 := (Submodule.mul_le.2 fun p hp q hq => Submodule.mul_mem_mul hp (he₂ hq)) h1
    exact pow_add_mul_le_pow_mul hP n (c' - k - e₂) h3
  have h4 : f ∈ Submodule.span R (((Submodule.span A SJ) ^ n * Submodule.span A G : Submodule A K) : Set K) := by
    have : f = b⁻¹ * (b * f) := by rw [← mul_assoc, inv_mul_cancel₀ hbu.2.1, one_mul]
    rw [this]
    exact mul_mem_span hbu.2.2 (subset_span h2)
  rw [span_coe_mul hAR, span_coe_pow hAR, span_coe_span hAR, span_coe_span hAR] at h4
  refine (Submodule.mul_le.2 fun p hp q hq => Submodule.mul_mem_mul hp ?_) h4
  refine (Submodule.span_le.2 ?_) hq
  rintro _ ⟨i, hiA, hin, s, hs, rfl⟩
  exact subset_span ⟨i, ⟨hAR hiA, fun _ => hin⟩, s, subset_span hs, rfl⟩

end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
