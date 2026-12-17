import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem valuesDivisible : ValuesDivisible.{u} := by
  intro p e kF _ D _ g hg n hn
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

theorem isAlgClosed_residueField_of_isAlgClosed (p : ℕ) (e : ℝ) (kF : Type u) [Field kF] (D : MixedCharValuedField p e kF) [IsAlgClosed D.F] : IsAlgClosed kF := by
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

theorem isAlgClosedResidueField : IsAlgClosedResidueField.{u} := by
  intro p e kF κ _ _ D _ ι
  have := isAlgClosed_residueField_of_isAlgClosed p e kF D
  exact IsAlgClosed.of_ringEquiv kF ι.fieldRange (RingEquiv.ofBijective ι.rangeRestrictField
    ⟨ι.rangeRestrictField.injective, ι.rangeRestrictField_bijective.2⟩)

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
