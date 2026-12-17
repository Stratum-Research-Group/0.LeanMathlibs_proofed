import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleMonomialComparison
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace ChartExponentInjectivity
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {x z : K} (hx : IsUnitIn R x) (hz : IsUnitIn R z) : IsUnitIn R (x * z) :=
  ⟨mul_mem hx.1 hz.1, mul_ne_zero hx.2.1 hz.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hz.2.2⟩

end ChartExponentInjectivity

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentInjectivity Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentInjectivity in
theorem chartExponentMemUnitFaceGroup_of_specLocalizationProperties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : ChartExponentMemUnitFaceGroup vk := by
  intro K _ _ π A r c d e Q y W a₀ hC R hR q hq0 hU
  obtain ⟨-, hQ, ⟨hPA, hEt⟩, hInd, -⟩ := hC
  obtain ⟨hloc, hAR, hlocOf⟩ := hB.spec_iff.1 hR
  have hS : nonunitsIn R = span R (nonunitsIn R) := (hB.nonU_add hloc).symm
  obtain ⟨c₀, hc0, hcq, h2Q⟩ : ∃ c₀ : k, c₀ ≠ 0 ∧ (c₀ * q.1, q.2) ∈ Q ∧ ((c₀, 0) : k × (Fin r → ℤ)) ∈ Q := by
    have hQ' := hQ
    obtain ⟨m, t, -, hQt⟩ := hQ'
    obtain ⟨c₀, h0, h1, h2⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) t q
    exact ⟨c₀, h0, by rw [hQt]; exact h2, by rw [hQt]; exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid h1⟩
  have hmemP : ∀ b ∈ Q, monomialTerm e b ∈ monoidTermAlgebra (vk := vk) e Q y W :=
    fun b hb => Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, hb, rfl⟩))
  obtain ⟨α, hα, β, hβ, hβU, hx⟩ := hlocOf _ hU.1
  have hβ0 : β ≠ 0 := hβU.2.1
  have ht1 : monomialTerm e (c₀ * q.1, q.2) = algebraMap k K c₀ * monomialTerm e q := by
    rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const e c₀, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul, zero_add]
  have ht2 : monomialTerm e ((c₀, 0) : k × (Fin r → ℤ)) = algebraMap k K c₀ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const e c₀
  have hc0K : algebraMap k K c₀ ≠ 0 := (map_ne_zero _).2 hc0
  have hb : β * (α / β) = α := by field_simp
  have key : β * monomialTerm e (c₀ * q.1, q.2) = α * monomialTerm e ((c₀, 0) : k × (Fin r → ℤ)) := by
    rw [ht1, ht2, hx]
    calc β * (algebraMap k K c₀ * (α / β)) = algebraMap k K c₀ * (β * (α / β)) := by ring
      _ = α * algebraMap k K c₀ := by rw [hb, mul_comm]
  obtain ⟨t, ht, htU, h', hh', heq⟩ := exists_isUnitIn_mul_eq_of_isEtaleInclusion hPA hAR hEt hS (hmemP _ hcq) (hmemP _ h2Q) hα hβ hβU key
  have heq' : t * monomialTerm e q = h' := by
    rw [ht1, ht2] at heq
    apply mul_right_cancel₀ hc0K
    rw [← heq]; ring
  obtain ⟨f, hf, hf0, hfU, hfq⟩ := ChartExponentInjectivity.exists_isUnitIn_monomialTerm_and_mul_mem hQ hInd (hPA.trans hAR) hS ht htU hh' heq'
  have hz : IsUnitIn R (monomialTerm e (f.1 * q.1, f.2 + q.2)) := by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]; exact isUnitIn_mul hfU hU
  have e1 : q.2 = (f.2 + q.2) - f.2 := by abel
  rw [e1]
  exact sub_mem (AddSubgroup.subset_closure ⟨_, hfq, mul_ne_zero hf0 hq0, hz, rfl⟩)
    (AddSubgroup.subset_closure ⟨f, hf, hf0, hfU, rfl⟩)
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
