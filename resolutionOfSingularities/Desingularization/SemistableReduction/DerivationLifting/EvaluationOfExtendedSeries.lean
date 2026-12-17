import Desingularization.SeparableResidueExtensions.NormedFieldResidue
import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
import Desingularization.SemistableReduction.DerivationLifting.NormBoundsForBasis
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendedSeriesEvaluation

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

def evaluationOfExtendedSeries {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind} (Y : LevelData p η t j hj κ) : Set P :=
  {x | ∃ (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀), (f : MvPowerSeries (Fin n) Y.P₀) = extendVars hj g ∧ x = Y.ξ f}

theorem evaluationOfExtendedSeries_exists_orthonormal_basis {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}
    (Y : LevelData p η t j hj κ) [Fact p.Prime] [CharP P p] :
    (1 : P) ∈ evaluationOfExtendedSeries Y ∧ (∀ x ∈ evaluationOfExtendedSeries Y, ∀ y ∈ evaluationOfExtendedSeries Y, x * y ∈ evaluationOfExtendedSeries Y) ∧ (evaluationOfExtendedSeries Y ⊆ (Y.Kj : Set P)) ∧
    ∃ (d : ℕ) (E : Fin d → P), (∀ i, E i ∈ evaluationOfExtendedSeries Y ∧ ‖E i‖ ≤ 1) ∧
      (∀ c : Fin d → P, (∀ i, c i ∈ Y.T.K') → ∀ i, ‖c i‖ ≤ ‖∑ l, c l * E l‖) ∧
      (∀ x ∈ evaluationOfExtendedSeries Y, ∃ c : Fin d → P, (∀ l, c l ∈ Y.T.K') ∧ x = ∑ l, c l * E l) ∧
      ∃ e : ℕ, ∀ i, ∃ c ∈ Y.T.K', ‖c‖ ≤ 1 ∧ ‖E i ^ p ^ e - c‖ < 1 := by
  classical
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, ⟨e, cc, hcc, hpow⟩⟩ := Y.st₀.quot
  have hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas i) := fun i => ⟨1, hbas i⟩
  have memDY : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ExtendVarsEvaluation.evaluationExtendVars Y g ∈ evaluationOfExtendedSeries Y := fun g hg =>
    ⟨⟨extendVars hj g, (Y.O_eq _).2 (BaseFiberDescent.isBdd_extendVars hj hg)⟩, g, rfl, ExtendVarsEvaluation.evaluationExtendVars_eq_seriesEvaluation Y hg⟩
  have ofDY : ∀ x ∈ evaluationOfExtendedSeries Y, ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ x = ExtendVarsEvaluation.evaluationExtendVars Y g := by
    rintro x ⟨f, g, hf, rfl⟩
    exact ⟨g, ExtendVarsEvaluation.isBdd_of_isBdd_extendVars hj (hf ▸ (Y.O_eq _).1 f.2), ExtendVarsEvaluation.seriesEvaluation_eq_evaluationExtendVars Y f g hf⟩
  refine ⟨?_, ?_, ?_, d, fun i => ExtendVarsEvaluation.evaluationExtendVars Y (bas i),
    fun i => ⟨memDY _ (hb i), ExtendVarsEvaluation.norm_evaluationExtendVars_basis_le_one Y bas hbas i⟩,
    fun c hc i => ExtendVarsEvaluation.norm_le_norm_sum_mul_basis_of_mem_coeffField Y bas hbas hiso c hc i, ?_, e, fun i => ?_⟩
  · rw [← ExtendVarsEvaluation.evaluationExtendVars_one Y]; exact memDY 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  · intro x hx y hy
    obtain ⟨g, hg, rfl⟩ := ofDY x hx
    obtain ⟨g', hg', rfl⟩ := ofDY y hy
    rw [← ExtendVarsEvaluation.evaluationExtendVars_mul Y hg hg']; exact memDY _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg')
  · intro x hx
    rw [Y.Kj_eq]
    exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure hx)
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := ofDY x hx
    obtain ⟨c, hc, hgc⟩ := hdec g hg
    refine ⟨fun l => ExtendVarsEvaluation.evaluationExtendVars Y (MvPowerSeries.subst Y.w₀ (c l)),
      fun l => ExtendVarsEvaluation.mem_coeffField_of_memEvaluatedInitialSubst Y ⟨c l, hc l, rfl⟩, ?_⟩
    have hs : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.subst Y.w₀ (c l)) := fun l => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw (hc l)
    rw [hgc, ExtendVarsEvaluation.evaluationExtendVars_sum Y _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hs l) (hb l)]
    exact Finset.sum_congr rfl fun l _ => ExtendVarsEvaluation.evaluationExtendVars_mul Y (hs l) (hb l)
  · obtain ⟨g, hg, hle⟩ := hpow (bas i) (hbas i)
    have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hg⟩
    have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw hgb
    refine ⟨ExtendVarsEvaluation.evaluationExtendVars Y (MvPowerSeries.subst Y.w₀ g), ExtendVarsEvaluation.mem_coeffField_of_memEvaluatedInitialSubst Y ⟨g, hgb, rfl⟩, ?_, ?_⟩
    · exact (ExtendVarsEvaluation.norm_evaluationExtendVars_subst_initialLevelSeries_le Y hgb).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hg)
    · rw [← ExtendVarsEvaluation.evaluationExtendVars_pow Y (hb i), ← ExtendVarsEvaluation.evaluationExtendVars_sub Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hb i) _) hs,
        ExtendVarsEvaluation.norm_evaluationExtendVars Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hb i) _) hs)]
      exact hle.trans_lt hcc

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendedSeriesEvaluation
