import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.StandardPresentationDerivative
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monic_eval_mul_eq_zero_of_isIntegral {B : Subalgebra (groundValuationRing k w) Ω} {f : Ω} (hf : IsIntegral (localizationAtCenterSubalgebra w B) f) :
    ∃ s ∈ B, w s = 1 ∧ ∃ q : Polynomial Ω, q.Monic ∧ (∀ i, q.coeff i ∈ B) ∧ q.eval (s * f) = 0 := by
  classical
  obtain ⟨p0, hp0m, hp0⟩ := hf
  set p := p0.map (algebraMap (localizationAtCenterSubalgebra w B) Ω)
  have hpm : p.Monic := hp0m.map _
  have hpc : ∀ i, p.coeff i ∈ localizationAtCenterSubalgebra w B := fun i => by rw [coeff_map]; exact (p0.coeff i).2
  have hp : aeval f p = 0 := by rw [aeval_def, eval₂_map]; simpa [aeval_def] using hp0
  choose g hg h hh hh1 hgh using hpc
  set n := p.natDegree
  set s := ∏ i ∈ Finset.range n, h i
  have hs : s ∈ B := Subalgebra.prod_mem _ fun i _ => hh i
  have hs1 : w s = 1 := by simp [s, map_prod, hh1]
  refine ⟨s, hs, hs1, p.scaleRoots s, ?_, fun i => ?_, ?_⟩
  · show (p.scaleRoots s).leadingCoeff = 1
    rw [leadingCoeff, natDegree_scaleRoots, coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one]
    exact hpm
  · rw [coeff_scaleRoots]
    by_cases hi : i < n
    · have hi' : n - i = (n - i - 1) + 1 := by omega
      have hps : p.coeff i * s = g i * ∏ j ∈ (Finset.range n).erase i, h j := by
        have hh0 : h i ≠ 0 := fun h0 => by
          have e := hh1 i
          rw [h0, map_zero] at e
          exact zero_ne_one e
        rw [hgh i, show s = h i * ∏ j ∈ (Finset.range n).erase i, h j from
          (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)).symm]
        field_simp
      rw [hi', pow_succ]
      have e : p.coeff i * (s ^ (n - i - 1) * s) = s ^ (n - i - 1) * (p.coeff i * s) := by ring
      rw [e, hps]
      exact mul_mem (pow_mem hs _) (mul_mem (hg i) (Subalgebra.prod_mem _ fun j _ => hh j))
    · rw [show n - i = 0 by omega, pow_zero, mul_one]
      rcases Nat.lt_or_ge n i with h2 | h2
      · rw [coeff_eq_zero_of_natDegree_lt h2]
        exact zero_mem _
      · rw [show i = n by omega, show p.coeff n = 1 from hpm]
        exact one_mem _
  · have := scaleRoots_aeval_eq_zero (r := s) hp
    simpa [aeval_def] using this

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
