import Desingularization.SeparableResidueExtensions.NormedFieldResidue
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.PolydiscSubstitutions.CoeffFieldBasisNorm
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

def boundedEvalBaseImage {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ) : Set P :=
  {x | ∃ (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀), (f : MvPowerSeries (Fin n) Y.P₀) = baseToAll hj g ∧ x = Y.ξ f}

theorem exists_orthogonalBasis_boundedEvalBaseImage {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
    (Y : DescentLevel p η t j hj κ) [Fact p.Prime] [CharP P p] :
    (1 : P) ∈ boundedEvalBaseImage Y ∧ (∀ x ∈ boundedEvalBaseImage Y, ∀ y ∈ boundedEvalBaseImage Y, x * y ∈ boundedEvalBaseImage Y) ∧ (boundedEvalBaseImage Y ⊆ (Y.Kj : Set P)) ∧
    ∃ (d : ℕ) (E : Fin d → P), (∀ i, E i ∈ boundedEvalBaseImage Y ∧ ‖E i‖ ≤ 1) ∧
      (∀ c : Fin d → P, (∀ i, c i ∈ Y.T.K') → ∀ i, ‖c i‖ ≤ ‖∑ l, c l * E l‖) ∧
      (∀ x ∈ boundedEvalBaseImage Y, ∃ c : Fin d → P, (∀ l, c l ∈ Y.T.K') ∧ x = ∑ l, c l * E l) ∧
      ∃ e : ℕ, ∀ i, ∃ c ∈ Y.T.K', ‖c‖ ≤ 1 ∧ ‖E i ^ p ^ e - c‖ < 1 := by
  classical
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, ⟨e, cc, hcc, hpow⟩⟩ := Y.st₀.quot
  have hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas i) := fun i => ⟨1, hbas i⟩
  have memDY : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → BaseCoordinateChange.boundedEvalBaseToAll Y g ∈ boundedEvalBaseImage Y := fun g hg =>
    ⟨⟨baseToAll hj g, (Y.O_eq _).2 (DescendedModel.hasBoundedCoeffs_baseToAll hj hg)⟩, g, rfl, BaseCoordinateChange.boundedEvalBaseToAll_eq_boundedEval Y hg⟩
  have ofDY : ∀ x ∈ boundedEvalBaseImage Y, ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ x = BaseCoordinateChange.boundedEvalBaseToAll Y g := by
    rintro x ⟨f, g, hf, rfl⟩
    exact ⟨g, BaseCoordinateChange.hasBoundedCoeffs_of_baseToAll hj (hf ▸ (Y.O_eq _).1 f.2), BaseCoordinateChange.boundedEval_eq_boundedEvalBaseToAll Y f g hf⟩
  refine ⟨?_, ?_, ?_, d, fun i => BaseCoordinateChange.boundedEvalBaseToAll Y (bas i),
    fun i => ⟨memDY _ (hb i), BaseCoordinateChange.norm_boundedEvalBaseToAll_basis_le_one Y bas hbas i⟩,
    fun c hc i => BaseCoordinateChange.norm_le_norm_sum_mul_basis_of_mem_coeffField Y bas hbas hiso c hc i, ?_, e, fun i => ?_⟩
  · rw [← BaseCoordinateChange.boundedEvalBaseToAll_one Y]; exact memDY 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  · intro x hx y hy
    obtain ⟨g, hg, rfl⟩ := ofDY x hx
    obtain ⟨g', hg', rfl⟩ := ofDY y hy
    rw [← BaseCoordinateChange.boundedEvalBaseToAll_mul Y hg hg']; exact memDY _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg')
  · intro x hx
    rw [Y.Kj_eq]
    exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure hx)
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := ofDY x hx
    obtain ⟨c, hc, hgc⟩ := hdec g hg
    refine ⟨fun l => BaseCoordinateChange.boundedEvalBaseToAll Y (MvPowerSeries.subst Y.w₀ (c l)),
      fun l => BaseCoordinateChange.mem_coeffField_of_isInBaseCoordChangeImage Y ⟨c l, hc l, rfl⟩, ?_⟩
    have hs : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.subst Y.w₀ (c l)) := fun l => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw (hc l)
    rw [hgc, BaseCoordinateChange.boundedEvalBaseToAll_sum Y _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hs l) (hb l)]
    exact Finset.sum_congr rfl fun l _ => BaseCoordinateChange.boundedEvalBaseToAll_mul Y (hs l) (hb l)
  · obtain ⟨g, hg, hle⟩ := hpow (bas i) (hbas i)
    have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hg⟩
    have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw hgb
    refine ⟨BaseCoordinateChange.boundedEvalBaseToAll Y (MvPowerSeries.subst Y.w₀ g), BaseCoordinateChange.mem_coeffField_of_isInBaseCoordChangeImage Y ⟨g, hgb, rfl⟩, ?_, ?_⟩
    · exact (BaseCoordinateChange.norm_boundedEvalBaseToAll_subst_le_supNorm Y hgb).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hg)
    · rw [← BaseCoordinateChange.boundedEvalBaseToAll_pow Y (hb i), ← BaseCoordinateChange.boundedEvalBaseToAll_sub Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hb i) _) hs,
        BaseCoordinateChange.norm_boundedEvalBaseToAll Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hb i) _) hs)]
      exact hle.trans_lt hcc

end Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation
