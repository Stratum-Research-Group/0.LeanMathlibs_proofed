import Desingularization.SemistableReduction.DerivationLifting.ExtendedVariables
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendVarsEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (f : ι → P) {M : ℝ} (hM : 0 < M) (h : ∀ i ∈ s, ‖f i‖ < M) :
    ‖∑ i ∈ s, f i‖ < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma le_norm_of_norm_sub_lt {x y : P} (h : ‖x - y‖ < ‖x‖) : ‖x‖ ≤ ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖y‖ ‖x - y‖ := by
    have := IsUltrametricDist.norm_add_le_max y (x - y)
    rwa [add_sub_cancel] at this
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd (h2.trans_lt h) (lt_irrefl _)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}
    (Y : LevelData p η t j hj κ)
    {d : ℕ} (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hbas : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i))
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) →
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst Y.w₀ (c i') * bas i'))

include hbas in
lemma norm_evaluationExtendVars_basis_le_one (l : Fin d) : ‖evaluationExtendVars Y (bas l)‖ ≤ 1 := by
  rw [norm_evaluationExtendVars Y ⟨1, hbas l⟩]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hbas l)

include hbas hiso in
lemma norm_evaluation_subst_le_norm_sum_mul_basis (a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (ha : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a l)) (i : Fin d) :
    ‖evaluationExtendVars Y (subst Y.w₀ (a i))‖ ≤ ‖∑ l, evaluationExtendVars Y (subst Y.w₀ (a l)) * evaluationExtendVars Y (bas l)‖ := by
  have hs : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst Y.w₀ (a l)) := fun l => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y) (ha l)
  have hb : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas l) := fun l => ⟨1, hbas l⟩
  have e : ∑ l, evaluationExtendVars Y (subst Y.w₀ (a l)) * evaluationExtendVars Y (bas l) = evaluationExtendVars Y (∑ l, subst Y.w₀ (a l) * bas l) := by
    rw [evaluationExtendVars_sum Y _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hs l) (hb l)]
    exact Finset.sum_congr rfl fun l _ => (evaluationExtendVars_mul Y (hs l) (hb l)).symm
  rw [e, norm_evaluationExtendVars Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hs l) (hb l))]
  exact (norm_evaluationExtendVars_subst_initialLevelSeries_le Y (ha i)).trans (hiso a ha i)

include hbas hiso in
lemma norm_div_le_norm_sum_div_mul_basis (r s : Fin d → P) (hr : ∀ l, MemEvaluatedInitialSubst Y (r l)) (hs : ∀ l, MemEvaluatedInitialSubst Y (s l)) (hs0 : ∀ l, s l ≠ 0)
    (i : Fin d) : ‖r i / s i‖ ≤ ‖∑ l, r l / s l * evaluationExtendVars Y (bas l)‖ := by
  classical
  have hS0 : (∏ l, s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs0 l
  have hmem : ∀ l, MemEvaluatedInitialSubst Y (r l / s l * ∏ l, s l) := by
    intro l
    have : r l / s l * ∏ l, s l = r l * ∏ m ∈ Finset.univ.erase l, s m := by
      rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ l)]
      field_simp [hs0 l]
    rw [this]
    exact memEvaluatedInitialSubst_mul Y (hr l) (memEvaluatedInitialSubst_prod Y _ _ hs)
  choose a ha hae using hmem
  have h := norm_evaluation_subst_le_norm_sum_mul_basis Y bas hbas hiso a ha i
  simp_rw [← hae] at h
  have e2 : ∑ l, r l / s l * (∏ l, s l) * evaluationExtendVars Y (bas l) = (∏ l, s l) * ∑ l, r l / s l * evaluationExtendVars Y (bas l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e2, norm_mul, norm_mul, mul_comm ‖∏ l, s l‖] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hS0)

lemma exists_div_approx_of_mem_coeffField (x : P) (hx : x ∈ Y.T.K') : ∃ r s : P, MemEvaluatedInitialSubst Y r ∧ MemEvaluatedInitialSubst Y s ∧ s ≠ 0 ∧
    ((x = 0 ∧ r = 0) ∨ ‖x - r / s‖ < ‖x‖) := by
  by_cases h0 : x = 0
  · exact ⟨0, 1, memEvaluatedInitialSubst_zero Y, memEvaluatedInitialSubst_one Y, one_ne_zero, Or.inl ⟨h0, rfl⟩⟩
  obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ := Y.K'_imm x hx h0
  refine ⟨Y.ξ a, Y.ξ b, ⟨g, hg, seriesEvaluation_eq_evaluationExtendVars Y a _ ha⟩, ⟨g', hg', seriesEvaluation_eq_evaluationExtendVars Y b _ hb⟩, ?_, Or.inr hlt⟩
  intro hb0
  rw [hb0, div_zero, sub_zero] at hlt
  exact lt_irrefl _ hlt

include hbas hiso in
lemma norm_le_norm_sum_mul_basis_of_mem_coeffField (c : Fin d → P) (hc : ∀ i, c i ∈ Y.T.K') (i : Fin d) :
    ‖c i‖ ≤ ‖∑ l, c l * evaluationExtendVars Y (bas l)‖ := by
  classical
  choose r s hr hs hs0 hap using fun l => exists_div_approx_of_mem_coeffField Y (c l) (hc l)
  by_contra hlt
  rw [not_le] at hlt
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun l => ‖c l‖
  set M := ‖c i₀‖
  have hM : 0 < M := (norm_nonneg _).trans_lt (hlt.trans_le (hi₀ i))
  have hc0 : c i₀ ≠ 0 := norm_pos_iff.1 hM
  have hap₀ : ‖c i₀ - r i₀ / s i₀‖ < M := by
    rcases hap i₀ with h | h
    · exact absurd h.1 hc0
    · exact h
  have h1 : M ≤ ‖∑ l, r l / s l * evaluationExtendVars Y (bas l)‖ :=
    (le_norm_of_norm_sub_lt hap₀).trans (norm_div_le_norm_sum_div_mul_basis Y bas hbas hiso r s hr hs hs0 i₀)
  have hD : ‖∑ l, (r l / s l - c l) * evaluationExtendVars Y (bas l)‖ < M := by
    refine norm_sum_lt_of_forall_norm_lt _ _ hM fun l _ => ?_
    rw [norm_mul]
    rcases hap l with h | h
    · rw [h.1, h.2, zero_div, sub_zero, norm_zero, zero_mul]
      exact hM
    · rw [norm_sub_rev]
      calc ‖c l - r l / s l‖ * ‖evaluationExtendVars Y (bas l)‖ ≤ ‖c l - r l / s l‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_evaluationExtendVars_basis_le_one Y bas hbas l) (norm_nonneg _)
        _ < M := by
            rw [mul_one]
            exact h.trans_le (hi₀ l)
  have e : ∑ l, r l / s l * evaluationExtendVars Y (bas l) =
      ∑ l, c l * evaluationExtendVars Y (bas l) + ∑ l, (r l / s l - c l) * evaluationExtendVars Y (bas l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 := (IsUltrametricDist.norm_add_le_max (∑ l, c l * evaluationExtendVars Y (bas l))
    (∑ l, (r l / s l - c l) * evaluationExtendVars Y (bas l))).trans_lt (max_lt (hlt.trans_le (hi₀ i)) hD)
  rw [← e] at h2
  exact lt_irrefl _ (h1.trans_lt h2)

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendVarsEvaluation
