import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialIdealTaylorBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace NonunitSubmodules
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_submodule_coe_eq_nonunitsIn {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) :
    ∃ P : Submodule R K, (P : Set K) = nonunitsIn R :=
  ⟨Submodule.span R _, C.maxl.symm⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_isUnitIn_div_of_mem_span {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {m : K} (hm : m ≠ 0) {S : Set K}
    (hS : S ⊆ span R {m}) (hmS : m ∈ span R S) : ∃ s ∈ S, IsUnitIn R (m / s) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨P, hP⟩ := exists_submodule_coe_eq_nonunitsIn C
  let N : Submodule R K := P.map (LinearMap.mulLeft R m)
  have hSN : S ⊆ (N : Set K) := by
    intro s hs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hS hs)
    rw [Subalgebra.smul_def, smul_eq_mul] at ht
    have htR : (t : K) ∈ R := t.2
    by_cases hu : IsUnitIn R (t : K)
    · exfalso
      apply hno s hs
      have ht0 : (t : K) ≠ 0 := hu.2.1
      have : m / s = (t : K)⁻¹ := by rw [← ht]; field_simp
      rw [this]
      exact ⟨hu.2.2, inv_ne_zero ht0, by rw [inv_inv]; exact htR⟩
    · have htP : (t : K) ∈ (P : Set K) := by rw [hP]; exact ⟨htR, hu⟩
      exact ⟨t, htP, by simp [LinearMap.mulLeft_apply, ← ht, mul_comm]⟩
  have hmN : m ∈ N := by
    have : Submodule.span R S ≤ N := Submodule.span_le.2 hSN
    exact this hmS
  obtain ⟨t, htP, htm⟩ := hmN
  simp only [LinearMap.mulLeft_apply] at htm
  have ht1 : t = 1 := by
    have : m * t = m * 1 := by rw [mul_one]; exact htm
    exact mul_left_cancel₀ hm this
  have h1 : (1 : K) ∈ nonunitsIn R := by rw [← hP, ← ht1]; exact htP
  exact h1.2 (isUnitIn_one R)

end NonunitSubmodules
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NonunitSubmodules

theorem monomialEqUnitMulTerm_of_taylorCoeffSpanOfMemRadical (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hTP : TaylorMapExistsUnique vk)
    (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (hML : TaylorStableIdealEqSpanTerms vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) : MonomialEqUnitMulTerm vk := by
  intro K _ _ π R hpt C m hm
  obtain ⟨τ, h0, hτ, -⟩ := (hTP K π R hpt C).1 1
  have hR := UnitsWithCoefficients.hasCoeffsIn_of_isLogTranslation hTP hpt C τ h0 hτ
  have hcm := UnitsWithCoefficients.hasCoeffsIn_span_of_mem_monomials hSA hTaylorCoeffSpanOfMemRadical hpt C τ h0 hτ hR hm
  have hI : ∀ f ∈ span R {m}, HasCoeffsIn (span R {m}) (τ f) :=
    UnitsWithCoefficients.hasCoeffsIn_span_of_mem_span hSA τ hR (T := {m}) (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hcm)
  have hSpanSubset : span R {m} ⊆ R := fun f hf => MonomialRadicals.mem_of_mem_span (Set.singleton_subset_iff.2 hm.1) hf
  have hgen := hML K π R hpt C τ (span R {m}) h0 hτ hSpanSubset (MonomialRadicals.span_span R {m}) hI
  have hmS : m ∈ span R (span R {m} ∩ {x | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ x = monomialTerm C.e q}) := by
    rw [← hgen]; exact MonomialRadicals.mem_span_singleton_self R m
  obtain ⟨s, ⟨-, q, hq, hq0, rfl⟩, hu⟩ := exists_isUnitIn_div_of_mem_span C hm.2.1 Set.inter_subset_left hmS
  exact ⟨q, hq, hq0, hu⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
