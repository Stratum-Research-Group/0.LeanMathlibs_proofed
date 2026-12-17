import Desingularization.SemistableReduction.SncBlowups.PreparedCharts
import Desingularization.MaximalIdealGenerators.TranscendentalPowersIndependent
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spansFractionField_of_isPureTranscendentalExtension (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hV : IsPureTranscendentalExtension i v) (S : Subalgebra k K) (hS : SpansFractionField S)
    (T : Subalgebra k K') (hST : ∀ f ∈ S, i f ∈ T) (hvT : ∀ a, v a ∈ T) : SpansFractionField T := by
  refine Desingularization.Families.TranscendentalPowers.exists_eq_div_of_adjoin_eq_top_of_subset_closure T (Set.range i ∪ Set.range v) hV.2 ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := hS f
    rw [map_div₀]
    exact Subfield.div_mem _ (Subfield.subset_closure (hST a ha)) (Subfield.subset_closure (hST b hb))
  · exact Subfield.subset_closure (hvT a)

theorem valuation_eq_one_of_isUnitIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenter R) {b : K} (hb : Desingularization.LogRegularModels.IsUnitIn R b) : w.v b = 1 := by
  have h1 := (hc.2 b hb.1).1
  have h2 : ¬ w.v b < 1 := fun h => ((hc.2 b hb.1).2.1 h) hb
  linarith [not_lt.1 h2]

theorem isUnitIn_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenter R) {b : K} (hb : b ∈ R) (h1 : w.v b = 1) :
    Desingularization.LogRegularModels.IsUnitIn R b := by
  by_contra h
  have := (hc.2 b hb).2.2 h
  linarith

theorem dominates_of_hasCenter (hB : SubalgebraSpectrumProperties k) {w : Desingularization.LogRegularModels.SeminormPoint k K} {A R R₂ : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hc : w.HasCenter R)
    (hc₂ : w.HasCenter R₂) (hA : A ≤ R₂) : Desingularization.LogRegularModels.Dominates R₂ R := by
  obtain ⟨-, hAR, hfr⟩ := hB.spec_iff.1 hR
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr x hx
    have hb1 := valuation_eq_one_of_isUnitIn hc hbu
    have hbu₂ := isUnitIn_of_hasCenter hc₂ (hA hb) hb1
    rw [div_eq_mul_inv]
    exact R₂.mul_mem (hA ha) hbu₂.2.2
  · have hlt : w.v f < 1 := (hc.2 f hf.1).2.2 hf.2
    have hx : f ∈ R₂ := by
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr f hf.1
      have hbu₂ := isUnitIn_of_hasCenter hc₂ (hA hb) (valuation_eq_one_of_isUnitIn hc hbu)
      rw [div_eq_mul_inv]
      exact R₂.mul_mem (hA ha) hbu₂.2.2
    exact ⟨hx, fun h => ((hc₂.2 f hx).2.1 hlt) h⟩

theorem dominates_map (i : K →ₐ[k] K') {R R₂ : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R₂ R) :
    Desingularization.LogRegularModels.Dominates (R₂.map i) (R.map i) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro g ⟨hg, hnu⟩
  obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hg
  have hfn : f ∈ Desingularization.LogRegularModels.nonUnits R := by
    refine ⟨hf, fun hu => hnu ⟨hg, by simpa using hu.2.1, ?_⟩⟩
    rw [← map_inv₀]
    exact Subalgebra.mem_map.2 ⟨_, hu.2.2, rfl⟩
  obtain ⟨hf₂, hnu₂⟩ := h.2 hfn
  refine ⟨Subalgebra.mem_map.2 ⟨f, hf₂, rfl⟩, fun hu => hnu₂ ⟨hf₂, fun h0 => hu.2.1 (by simp [h0]), ?_⟩⟩
  obtain ⟨f', hf', he⟩ := Subalgebra.mem_map.1 hu.2.2
  rw [← map_inv₀] at he
  rw [← i.injective he]
  exact hf'

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Desingularization.LogRegularModels.Dominates R₃ R₂) (h₂ : Desingularization.LogRegularModels.Dominates R₂ R₁) : Desingularization.LogRegularModels.Dominates R₃ R₁ :=
  ⟨h₂.1.trans h₁.1, fun _ hf => h₁.2 (h₂.2 hf)⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
