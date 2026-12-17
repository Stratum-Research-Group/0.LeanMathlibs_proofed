import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ResidueRing
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.Orthogonality
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

def partialDerivY {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : ExtensionKind} (Y : ChartDatum p η t j hj κ) : Set P :=
  {x | ∃ (f : Y.O) (g : series j Y.P₀), (f : MvPowerSeries (Fin n) Y.P₀) = chartLift hj g ∧ x = Y.ξ f}

theorem isOrthogonal_family {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : ExtensionKind}
    (Y : ChartDatum p η t j hj κ) [Fact p.Prime] [CharP P p] :
    (1 : P) ∈ partialDerivY Y ∧ (∀ x ∈ partialDerivY Y, ∀ y ∈ partialDerivY Y, x * y ∈ partialDerivY Y) ∧ (partialDerivY Y ⊆ (Y.Kj : Set P)) ∧
    ∃ (d : ℕ) (E : Fin d → P), (∀ i, E i ∈ partialDerivY Y ∧ ‖E i‖ ≤ 1) ∧
      (∀ c : Fin d → P, (∀ i, c i ∈ Y.T.K') → ∀ i, ‖c i‖ ≤ ‖∑ l, c l * E l‖) ∧
      (∀ x ∈ partialDerivY Y, ∃ c : Fin d → P, (∀ l, c l ∈ Y.T.K') ∧ x = ∑ l, c l * E l) ∧
      ∃ e : ℕ, ∀ i, ∃ c ∈ Y.T.K', ‖c‖ ≤ 1 ∧ ‖E i ^ p ^ e - c‖ < 1 := by
  classical
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, ⟨e, cc, hcc, hpow⟩⟩ := Y.st₀.quot
  have hb : ∀ i, IsBounded (bas i) := fun i => ⟨1, hbas i⟩
  have memDY : ∀ g : series j Y.P₀, IsBounded g → OrthogonalEmbedding.unitCoordinate Y g ∈ partialDerivY Y := fun g hg =>
    ⟨⟨chartLift hj g, (Y.O_eq _).2 (ComparisonSubstitution.hasBoundedCoeffs_embed hj hg)⟩, g, rfl, OrthogonalEmbedding.evalVar_eq Y hg⟩
  have ofDY : ∀ x ∈ partialDerivY Y, ∃ g, IsBounded g ∧ x = OrthogonalEmbedding.unitCoordinate Y g := by
    rintro x ⟨f, g, hf, rfl⟩
    exact ⟨g, OrthogonalEmbedding.hasBoundedCoeffs_of_embed hj (hf ▸ (Y.O_eq _).1 f.2), OrthogonalEmbedding.evalVar_of Y f g hf⟩
  refine ⟨?_, ?_, ?_, d, fun i => OrthogonalEmbedding.unitCoordinate Y (bas i),
    fun i => ⟨memDY _ (hb i), OrthogonalEmbedding.norm_eq Y bas hbas i⟩,
    fun c hc i => OrthogonalEmbedding.isOrthogonal_of_linearIndependent_residue Y bas hbas hiso c hc i, ?_, e, fun i => ?_⟩
  · rw [← OrthogonalEmbedding.evalVar_one Y]; exact memDY 1 hasBoundedCoeffs_one
  · intro x hx y hy
    obtain ⟨g, hg, rfl⟩ := ofDY x hx
    obtain ⟨g', hg', rfl⟩ := ofDY y hy
    rw [← OrthogonalEmbedding.evalVar_mul Y hg hg']; exact memDY _ (hasBoundedCoeffs_mul hg hg')
  · intro x hx
    rw [Y.Kj_eq]
    exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure hx)
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := ofDY x hx
    obtain ⟨c, hc, hgc⟩ := hdec g hg
    refine ⟨fun l => OrthogonalEmbedding.unitCoordinate Y (MvPowerSeries.subst Y.w₀ (c l)),
      fun l => OrthogonalEmbedding.algebraMap_mem_valuationRing Y ⟨c l, hc l, rfl⟩, ?_⟩
    have hs : ∀ l, IsBounded (MvPowerSeries.subst Y.w₀ (c l)) := fun l => InitialFormDecomposition.isBounded_subst hw (hc l)
    rw [hgc, OrthogonalEmbedding.evalVar_sum Y _ _ fun l => hasBoundedCoeffs_mul (hs l) (hb l)]
    exact Finset.sum_congr rfl fun l _ => OrthogonalEmbedding.evalVar_mul Y (hs l) (hb l)
  · obtain ⟨g, hg, hle⟩ := hpow (bas i) (hbas i)
    have hgb : IsBounded g := ⟨1, hg⟩
    have hs := InitialFormDecomposition.isBounded_subst hw hgb
    refine ⟨OrthogonalEmbedding.unitCoordinate Y (MvPowerSeries.subst Y.w₀ g), OrthogonalEmbedding.algebraMap_mem_valuationRing Y ⟨g, hgb, rfl⟩, ?_, ?_⟩
    · exact (OrthogonalEmbedding.norm_le_one_of_mem_valuationRing Y hgb).trans (supNorm_le zero_le_one hg)
    · rw [← OrthogonalEmbedding.evalVar_pow Y (hb i), ← OrthogonalEmbedding.evalVar_sub Y (hasBoundedCoeffs_pow (hb i) _) hs,
        OrthogonalEmbedding.norm_evalVar Y (hasBoundedCoeffs_sub (hasBoundedCoeffs_pow (hb i) _) hs)]
      exact hle.trans_lt hcc

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
