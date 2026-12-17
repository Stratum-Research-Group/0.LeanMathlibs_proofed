import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricChartAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselRootMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem hasMonomialDenominator_adjoin_of_isMonomial {K L : IntermediateField k Ω} (C : ValuationChart w K) (C' : ValuationChart w L) {a : Ω} (ha : a ≠ 0) (T : Set Ω)
    (hR : C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) T))
    (hT : ∀ z ∈ T, ∃ (c : k) (α : Option (Fin C.r) → ℤ), c ≠ 0 ∧ z = algebraMap k Ω c * laurentMonomial (prependFrame C a) α)
    (hCR : C.R ≤ C'.R) (humono : ∀ o, C'.IsMonomial (prependFrame C a o)) :
    ∀ A, C.HasMonomialDenominatorsOver A → ∀ f ∈ C'.R, C'.HasMonomialDenominator (A ⊔ Algebra.adjoin (groundValuationRing k w) {a}) f := by
  classical
  intro A hA f hf
  set u := prependFrame C a with hu
  obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_mem_iff_hasMonomialDenominator (A ⊔ Algebra.adjoin (groundValuationRing k w) {a})
  have hCD : ∀ f ∈ C.R, f ∈ D := fun f hf => (hD f).2
    (ValuationChart.HasMonomialDenominator.of_ring_le (C := C) hCR (fun i => humono (some i)) le_sup_left (hA.2 f hf))
  have huD : ∀ o, u o ∈ D := fun o => by
    cases o
    · exact hAD ((le_sup_right : Algebra.adjoin (groundValuationRing k w) {a} ≤ _) (Algebra.subset_adjoin rfl))
    · exact hCD _ (C.x_mem _).1
  have hzp : ∀ o (n : ℤ), u o ^ n ∈ D := by
    intro o n
    rcases n with n | n
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem (huD o) _
    · rw [zpow_negSucc, inv_eq_one_div]
      exact (hD _).2 (ValuationChart.HasMonomialDenominator.div (ValuationChart.HasMonomialDenominator.of_mem (one_mem _))
        ((hD _).1 (pow_mem (huD o) _)) ((humono o).pow _))
  have hmonD : ∀ α, laurentMonomial u α ∈ D := fun α => prod_mem fun o _ => hzp o (α o)
  have hconstD : ∀ c : k, c ≠ 0 → ∀ f ∈ D, algebraMap k Ω c * f ∈ D := fun c hc f hf =>
    (hD _).2 (ValuationChart.HasMonomialDenominator.mul (hasMonomialDenominator_algebraMap hc) ((hD f).1 hf))
  have hle : C.R ⊔ Algebra.adjoin (groundValuationRing k w) T ≤ D := by
    refine sup_le hCD (Algebra.adjoin_le ?_)
    intro z hz
    obtain ⟨c, α, hc, rfl⟩ := hT z hz
    exact hconstD c hc _ (hmonD α)
  have hBR : C.R ⊔ Algebra.adjoin (groundValuationRing k w) T ≤ C'.R := by
    rw [hR]
    exact le_centerSubalgebra _
  rw [hR] at hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_centerSubalgebra.1 hf
  exact ValuationChart.HasMonomialDenominator.div ((hD g).1 (hle hg)) ((hD h).1 (hle hh)) (C'.isMonomial_of_valuation_eq_one (hBR hh) hh1)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
