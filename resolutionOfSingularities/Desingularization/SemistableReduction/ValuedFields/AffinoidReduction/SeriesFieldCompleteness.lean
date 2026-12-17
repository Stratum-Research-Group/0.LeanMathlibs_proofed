import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ComparisonMapSurjective
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields

theorem seriesField_isComplete {p : ℕ} [Fact p.Prime] : seriesField.{u} p := by
  intro N _ _ _ σ τ _ _ _ _ u hu
  refine ⟨SeriesField σ N, inferInstance, inferInstance, inferInstance, BoundedIntegers σ N, zeta σ N, variableX,
    fun f => mem_integers_iff, norm_embedding, fun m => rfl, denseRange_embedding, ?_⟩
  intro c hc
  have hcO : ∀ i, c i = coeffInIntegers σ N (u i) := fun i => Subtype.ext (hc i)
  have he : (Sum.elim (fun i => zeta σ N (c i)) fun m => zeta σ N (variableX m)) = embedding σ N u := by
    funext m
    cases m with
    | inl i => simp only [Sum.elim_inl, embedding, hcO]
    | inr m => simp only [Sum.elim_inr, embedding]
  rw [he]
  refine ⟨fun x => comparisonMap_surjective hu x, fun a J => ⟨norm_comparisonMap hu a J, fun m => ?_⟩⟩
  cases m with
  | inl i =>
    simp only [embedding, Sum.elim_inl]
    rw [norm_embedding_integers]
    exact (hu.2 0 0).2 i
  | inr m =>
    simp only [embedding, Sum.elim_inr]
    rw [norm_embedding]
    exact (supNorm_X m).le

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
