import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartIntegralClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecOfAway
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def adjoinQuotients (O : Subalgebra vk.integer K) (Js : Set K) (g : K) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / g) '' Js)

theorem normalizedBlowupChart_eq_normalization (O : Subalgebra vk.integer K) (Js : Set K) (g : K) : normalizedBlowupChart O Js g = GlobalPrincipalization.normalization (adjoinQuotients O Js g) := rfl

section
variable {O ξ : Subalgebra vk.integer K} {Jset : Set K} {r : ℕ} {x : Fin r → K} {j g : K} {e : ℕ}

theorem mul_mem_weightedCenterIdeal {a b : K} (ha : a ∈ Jset) (hb : b ∈ coordinateFactorSet O ξ Jset x e) :
    a * b ∈ weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O := by
  rw [weightedCenterIdeal_eq_span_mul_coordinateFactorSet]
  exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem chartAlgebra_le_away (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) (hj : j ∈ Jset) (hj0 : j ≠ 0) (hg0 : g ≠ 0) :
    chartAlgebra O ξ Jset x j e ≤ away (adjoinQuotients O (weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O) g) (j ^ (e + 2 * e + 1) / g) := by
  set Js := weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O with hJs
  set W := away (adjoinQuotients O Js g) (j ^ (e + 2 * e + 1) / g) with hW
  have hDW : adjoinQuotients O Js g ≤ W := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hOW : O ≤ W := fun z hz => hDW (Algebra.subset_adjoin (Or.inl hz))
  have hu : (j ^ (e + 2 * e + 1) / g)⁻¹ ∈ W := Algebra.subset_adjoin (Or.inr rfl)
  have key : ∀ h ∈ Js, h / j ^ (e + 2 * e + 1) ∈ W := by
    intro h hh
    have e1 : h / j ^ (e + 2 * e + 1) = h / g * (j ^ (e + 2 * e + 1) / g)⁻¹ := by
      have := pow_ne_zero (e + 2 * e + 1) hj0
      field_simp
    rw [e1]
    exact W.mul_mem (hDW (Algebra.subset_adjoin (Or.inr ⟨h, hh, rfl⟩))) hu
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨f, hf, rfl⟩) | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
  · exact hOW hz
  · refine div_mem_of_mem_span hOW (fun f hf => ?_) f hf
    have := key _ (mul_mem_weightedCenterIdeal (x := x) (ξ := ξ) (O := O) (e := e) hf (pow_mem_coordinateFactorSet hj))
    have e1 : f * j ^ (e + 2 * e) / j ^ (e + 2 * e + 1) = f / j := by
      rw [pow_succ]; field_simp
    rwa [e1] at this
  · have := key _ (mul_mem_weightedCenterIdeal (x := x) (ξ := ξ) (O := O) (e := e) hj (apply_mem_coordinateFactorSet i))
    have e1 : j * x i / j ^ (e + 2 * e + 1) = x i / j ^ (e + 2 * e) := by
      rw [pow_succ]; field_simp
    rwa [e1] at this
  · obtain ⟨hfO, hfN⟩ := (mem_nonUnitIdeal_iff hξ hOξ).1 hf
    have := key _ (mul_mem_weightedCenterIdeal (x := x) (ξ := ξ) (O := O) (e := e) hj (pow_mul_mem_coordinateFactorSet hj (f := f) ⟨hfO, fun _ => hfN⟩))
    have e1 : j * (j ^ e * f) / j ^ (e + 2 * e + 1) = f / j ^ (2 * e) := by
      rw [show e + 2 * e + 1 = 2 * e + e + 1 by ring, pow_succ, pow_add]; field_simp
    rwa [e1] at this

theorem mem_spec_adjoinQuotients (hB : SpecLocalizationProperties vk) (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) (hj : j ∈ Jset) (hj0 : j ≠ 0) (hg0 : g ≠ 0) {B : Subalgebra vk.integer K}
    (hBC : B ∈ spec (chartAlgebra O ξ Jset x j e))
    (hDB : adjoinQuotients O (weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O) g ≤ B) (hu : IsUnitIn B (g / j ^ (e + 2 * e + 1))) :
    B ∈ spec (adjoinQuotients O (weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O) g) := by
  have hmem : j ^ (e + 2 * e + 1) / g ∈ adjoinQuotients O (weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O) g := by
    have h1 : j ^ (e + 2 * e + 1) ∈ weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O := by
      rw [pow_succ']
      exact mul_mem_weightedCenterIdeal hj (pow_mem_coordinateFactorSet hj)
    exact Algebra.subset_adjoin (Or.inr ⟨j ^ (e + 2 * e + 1), h1, rfl⟩)
  have h0 : j ^ (e + 2 * e + 1) / g ≠ 0 := div_ne_zero (pow_ne_zero _ hj0) hg0
  have hle : away (adjoinQuotients O (weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O) g) (j ^ (e + 2 * e + 1) / g) ≤ B := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | rfl)
    · exact hDB hz
    · rw [SetLike.mem_coe, inv_div]
      exact hu.1
  exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.mem_spec_and_isUnitIn_of_mem_spec_away hmem h0 (hB.mid hBC (chartAlgebra_le_away hξ hOξ hj hj0 hg0) hle)).1
end
end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
