import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

theorem exists_isValue_natCast_mul_eq (kF : Type u) [Field kF] (D : ValuedFieldWithResidue kF) [IsAlgClosed D.F] (g : ℝ) (hg : D.IsValue g) (n : ℕ) (hn : 0 < n) :
    ∃ h : ℝ, D.IsValue h ∧ (n : ℝ) * h = g := by
  obtain ⟨x, hx⟩ := hg
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  have h1 : ((D.v y : ℝ≥0) : ℝ) ^ n = Real.exp (-g) := by
    rw [← hx, ← hy, map_pow, NNReal.coe_pow]
  have h0 : 0 < ((D.v y : ℝ≥0) : ℝ) := by
    rcases (NNReal.coe_nonneg (D.v y)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hn.ne'] at h1
      exact absurd h1 (Real.exp_pos _).ne
  refine ⟨-Real.log ((D.v y : ℝ≥0) : ℝ), ⟨y, by rw [neg_neg, Real.exp_log h0]⟩, ?_⟩
  have h2 := congrArg Real.log h1
  rw [Real.log_pow, Real.log_exp] at h2
  linarith

theorem isAlgClosed_residueField_of_isAlgClosed (kF : Type u) [Field kF] (D : ValuedFieldWithResidue kF) [IsAlgClosed D.F] : IsAlgClosed kF := by
  refine IsAlgClosed.of_exists_root kF fun q hq hirr => ?_
  obtain ⟨Q, hQ, hdeg, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts q).2 (Polynomial.map_surjective D.ρ D.ρ_surj q)) hq
  have hd : (Q.map D.v.integer.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hmon.map _).ne_zero, hmon.natDegree_map, hdeg]
    exact_mod_cast (Irreducible.natDegree_pos hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hx
  have hint : IsIntegral D.v.integer x := ⟨Q, hmon, hx⟩
  have hmem : x ∈ D.v.integer := (Valuation.integer.integers D.v).mem_of_integral hint
  refine ⟨D.ρ ⟨x, hmem⟩, ?_⟩
  rw [← hQ, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have : Q.eval (⟨x, hmem⟩ : D.v.integer) = 0 := by
    apply Subtype.ext
    have h3 := Polynomial.eval₂_at_apply (p := Q) D.v.integer.subtype (⟨x, hmem⟩ : D.v.integer)
    simpa [hx] using h3.symm
  rw [this, map_zero]

theorem isAlgClosed_fieldRange_of_isAlgClosed (kF κ : Type u) [Field kF] [Field κ] (D : ValuedFieldWithResidue kF) [IsAlgClosed D.F] (ι : kF →+* κ) : IsAlgClosed ι.fieldRange := by
  have := isAlgClosed_residueField_of_isAlgClosed kF D
  exact IsAlgClosed.of_ringEquiv kF ι.fieldRange (RingEquiv.ofBijective ι.rangeRestrictField
    ⟨ι.rangeRestrictField.injective, ι.rangeRestrictField_bijective.2⟩)

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
