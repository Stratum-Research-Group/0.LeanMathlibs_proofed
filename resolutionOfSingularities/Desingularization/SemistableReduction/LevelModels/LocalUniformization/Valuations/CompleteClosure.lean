import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ClosureInCompletion
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  (E : IntermediateField k Ω)

theorem completeSpace_closureInCompletion : CompleteSpace (closureInCompletion w E) :=
  (Subfield.isClosed_topologicalClosure _).completeSpace_coe

theorem valuation_eq_of_minpoly_toCompletion_eq (x0 : Ω) (hx0 : x0 ∈ E) (h1 : 1 < w x0) {a b : Ω}
    (hai : IsIntegral (closureInCompletion w E) (toCompletion w a)) (hbi : IsIntegral (closureInCompletion w E) (toCompletion w b))
    (hab : minpoly (closureInCompletion w E) (toCompletion w a) = minpoly (closureInCompletion w E) (toCompletion w b)) : w a = w b := by
  let _ : NontriviallyNormedField (closureInCompletion w E) :=
    { (inferInstance : NormedField (closureInCompletion w E)) with
      non_trivial := ⟨⟨toCompletion w x0, toCompletion_mem_closureInCompletion w E x0 hx0⟩, by
        show 1 < ‖toCompletion w x0‖
        rw [norm_toCompletion]; exact_mod_cast h1⟩ }
  have := completeSpace_closureInCompletion w E
  let L := algebraicClosure (closureInCompletion w E) (Completion w)
  let nabs : AbsoluteValue L ℝ :=
    { toFun x := ‖(x : Completion w)‖
      map_mul' x y := by simp
      nonneg' x := norm_nonneg _
      eq_zero' x := by simp
      add_le' x y := by simpa using norm_add_le (x : Completion w) y }
  have hext : ∀ x : closureInCompletion w E, nabs (algebraMap (closureInCompletion w E) L x) = ‖x‖ := fun x => rfl
  have key : ∀ y : Ω, IsIntegral (closureInCompletion w E) (toCompletion w y) →
      (w y : ℝ) = spectralValue (minpoly (closureInCompletion w E) (toCompletion w y)) := by
    intro y hy
    have hmem : toCompletion w y ∈ L := (mem_algebraicClosure_iff').2 hy
    have h2 := spectralNorm_unique_field_norm_ext hext ⟨toCompletion w y, hmem⟩
    have e : minpoly (closureInCompletion w E) (⟨toCompletion w y, hmem⟩ : L) = minpoly (closureInCompletion w E) (toCompletion w y) :=
      (minpoly.algebraMap_eq (algebraMap L (Completion w)).injective _).symm
    have h3 : nabs ⟨toCompletion w y, hmem⟩ = w y := norm_toCompletion w y
    rw [← h3, h2, spectralNorm, e]
  have ha := key a hai
  have hb := key b hbi
  rw [hab, ← hb] at ha
  exact_mod_cast ha

theorem isConjugateInvariantValuation_of_henselization_eq [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hE : henselization w E = (E : Set Ω)) : IsConjugateInvariantValuation w E := by
  by_cases htriv : ∀ c ∈ E, c ≠ 0 → w c = 1
  · exact isConjugateInvariantValuation_of_trivial htriv
  push Not at htriv
  obtain ⟨c, hc, hc0, hc1⟩ := htriv
  obtain ⟨x0, hx0, h1⟩ : ∃ x0 ∈ E, 1 < w x0 := by
    rcases lt_or_gt_of_ne hc1 with h | h
    · refine ⟨c⁻¹, inv_mem hc, ?_⟩
      have hpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
      rw [map_inv₀]; exact (one_lt_inv₀ hpos).2 h
    · exact ⟨c, hc, h⟩
  apply isConjugateInvariantValuation_of_isSeparable p
  intro a b ha hb
  have hai := ha.isIntegral
  have hbm : minpoly E b = minpoly E a :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) hb (minpoly.monic hai)).symm
  have hbs : IsSeparable E b := by rw [IsSeparable, hbm]; exact ha
  have hma := minpoly_toCompletion_eq_map w E hE ha
  have hmb := minpoly_toCompletion_eq_map w E hE hbs
  rw [hbm] at hmb
  have hint : ∀ y : Ω, minpoly (closureInCompletion w E) (toCompletion w y) = (minpoly E a).map (toClosureInCompletion w E) →
      IsIntegral (closureInCompletion w E) (toCompletion w y) := by
    intro y hy
    by_contra h
    rw [minpoly.eq_zero h] at hy
    exact ((minpoly.monic hai).map (toClosureInCompletion w E)).ne_zero hy.symm
  exact (valuation_eq_of_minpoly_toCompletion_eq w E x0 hx0 h1 (hint a hma) (hint b hmb) (hma.trans hmb.symm)).symm

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion
