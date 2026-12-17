import Desingularization.SemistableReduction.InitialFrames.CompletionPowerExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.BoundedSeriesFields

theorem boundedSeriesCompletedFieldExists {p : ℕ} [Fact p.Prime] : BoundedSeriesCompletedFieldExists.{u} p := by
  intro N _ _ _ σ τ _ _ _ _ u hu
  refine ⟨CompletedField σ N, inferInstance, inferInstance, inferInstance, boundedSeriesSubring σ N, toCompletion σ N, boundedX,
    fun f => mem_boundedSeriesSubring_iff, norm_toCompletion, fun m => rfl, exists_norm_sub_div_toCompletion_lt, ?_⟩
  intro c hc
  have hcO : ∀ i, c i = constRingHom σ N (u i) := fun i => Subtype.ext (hc i)
  have he : (Sum.elim (fun i => toCompletion σ N (c i)) fun m => toCompletion σ N (boundedX m)) = generatorFamily σ N u := by
    funext m
    cases m with
    | inl i => simp only [Sum.elim_inl, generatorFamily, hcO]
    | inr m => simp only [Sum.elim_inr, generatorFamily]
  rw [he]
  refine ⟨fun x => exists_eq_sumMonomialPowCompletion hu x, fun a J => ⟨norm_pow_le_norm_sumMonomialPowCompletion hu a J, fun m => ?_⟩⟩
  cases m with
  | inl i =>
    simp only [generatorFamily, Sum.elim_inl]
    rw [norm_toCompletion_constRingHom]
    exact (hu.2 0 0).2 i
  | inr m =>
    simp only [generatorFamily, Sum.elim_inr]
    rw [norm_toCompletion]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le

end Desingularization.SemistableReduction.AffinoidFrames
