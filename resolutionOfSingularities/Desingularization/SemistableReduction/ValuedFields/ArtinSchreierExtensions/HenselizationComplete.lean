import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationComparison
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  (E : IntermediateField k Ω)

theorem completeSpace_henselizationField : CompleteSpace (henselizationField w E) :=
  (Subfield.isClosed_topologicalClosure _).completeSpace_coe

theorem valuation_eq_of_minpoly_eq (x0 : Ω) (hx0 : x0 ∈ E) (h1 : 1 < w x0) {a b : Ω}
    (hai : IsIntegral (henselizationField w E) (inclusion w a)) (hbi : IsIntegral (henselizationField w E) (inclusion w b))
    (hab : minpoly (henselizationField w E) (inclusion w a) = minpoly (henselizationField w E) (inclusion w b)) : w a = w b := by
  let _ : NontriviallyNormedField (henselizationField w E) :=
    { (inferInstance : NormedField (henselizationField w E)) with
      non_trivial := ⟨⟨inclusion w x0, embedding_mem w E x0 hx0⟩, by
        show 1 < ‖inclusion w x0‖
        rw [norm_embedding]; exact_mod_cast h1⟩ }
  have := completeSpace_henselizationField w E
  let L := algebraicClosure (henselizationField w E) (completion w)
  let nabs : AbsoluteValue L ℝ :=
    { toFun x := ‖(x : completion w)‖
      map_mul' x y := by simp
      nonneg' x := norm_nonneg _
      eq_zero' x := by simp
      add_le' x y := by simpa using norm_add_le (x : completion w) y }
  have hext : ∀ x : henselizationField w E, nabs (algebraMap (henselizationField w E) L x) = ‖x‖ := fun x => rfl
  have key : ∀ y : Ω, IsIntegral (henselizationField w E) (inclusion w y) →
      (w y : ℝ) = spectralValue (minpoly (henselizationField w E) (inclusion w y)) := by
    intro y hy
    have hmem : inclusion w y ∈ L := (mem_algebraicClosure_iff').2 hy
    have h2 := spectralNorm_unique_field_norm_ext hext ⟨inclusion w y, hmem⟩
    have e : minpoly (henselizationField w E) (⟨inclusion w y, hmem⟩ : L) = minpoly (henselizationField w E) (inclusion w y) :=
      (minpoly.algebraMap_eq (algebraMap L (completion w)).injective _).symm
    have h3 : nabs ⟨inclusion w y, hmem⟩ = w y := norm_embedding w y
    rw [← h3, h2, spectralNorm, e]
  have ha := key a hai
  have hb := key b hbi
  rw [hab, ← hb] at ha
  exact_mod_cast ha

theorem isometry_of_henselization [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hE : henselization w E = (E : Set Ω)) : HasIsomorphicValueGroup w E := by
  by_cases htriv : ∀ c ∈ E, c ≠ 0 → w c = 1
  · exact isometry_of_trivial htriv
  push Not at htriv
  obtain ⟨c, hc, hc0, hc1⟩ := htriv
  obtain ⟨x0, hx0, h1⟩ : ∃ x0 ∈ E, 1 < w x0 := by
    rcases lt_or_gt_of_ne hc1 with h | h
    · refine ⟨c⁻¹, inv_mem hc, ?_⟩
      have hpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
      rw [map_inv₀]; exact (one_lt_inv₀ hpos).2 h
    · exact ⟨c, hc, h⟩
  apply isometry_of_isSeparable p
  intro a b ha hb
  have hai := ha.isIntegral
  have hbm : minpoly E b = minpoly E a :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) hb (minpoly.monic hai)).symm
  have hbs : IsSeparable E b := by rw [IsSeparable, hbm]; exact ha
  have hma := minpoly_eq w E hE ha
  have hmb := minpoly_eq w E hE hbs
  rw [hbm] at hmb
  have hint : ∀ y : Ω, minpoly (henselizationField w E) (inclusion w y) = (minpoly E a).map (comparisonMap w E) →
      IsIntegral (henselizationField w E) (inclusion w y) := by
    intro y hy
    by_contra h
    rw [minpoly.eq_zero h] at hy
    exact ((minpoly.monic hai).map (comparisonMap w E)).ne_zero hy.symm
  exact (valuation_eq_of_minpoly_eq w E x0 hx0 h1 (hint a hma) (hint b hmb) (hma.trans hmb.symm)).symm

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry
