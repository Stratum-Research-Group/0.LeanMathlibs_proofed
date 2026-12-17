import Desingularization.LogResolution.OrthonormalFrames.PBasisSumRepresentation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion

theorem completedBoundedSeriesFieldExists {p : ℕ} [Fact p.Prime] : CompletedBoundedSeriesFieldExists.{u} p := by
  intro N _ _ _ σ τ _ _ _ _ u hu
  refine ⟨completion σ N, inferInstance, inferInstance, inferInstance, boundedSubring σ N, toCompletion σ N, boundedX,
    fun f => mem_boundedSubring, norm_toCompletion, fun m => rfl, exists_norm_sub_toCompletion_div_lt, ?_⟩
  intro c hc
  have hcO : ∀ i, c i = constBounded σ N (u i) := fun i => Subtype.ext (hc i)
  have he : (Sum.elim (fun i => toCompletion σ N (c i)) fun m => toCompletion σ N (boundedX m)) = basisFamily σ N u := by
    funext m
    cases m with
    | inl i => simp only [Sum.elim_inl, basisFamily, hcO]
    | inr m => simp only [Sum.elim_inr, basisFamily]
  rw [he]
  refine ⟨fun x => exists_eq_pBasisSum hu x, fun a J => ⟨norm_pow_le_norm_pBasisSum hu a J, fun m => ?_⟩⟩
  cases m with
  | inl i =>
    simp only [basisFamily, Sum.elim_inl]
    rw [norm_toCompletion_constBounded]
    exact (hu.2 0 0).2 i
  | inr m =>
    simp only [basisFamily, Sum.elim_inr]
    rw [norm_toCompletion]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le

end Desingularization.LogResolution.DeckTransformations
