import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ZPowIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isFractionSubalgebra_of_isPurelyTranscendentalBy (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hV : IsPurelyTranscendentalBy i v) (S : Subalgebra vk.integer K) (hS : IsFractionSubalgebra S)
    (T : Subalgebra vk.integer K') (hST : ∀ f ∈ S, i f ∈ T) (hvT : ∀ a, v a ∈ T) : IsFractionSubalgebra T := by
  refine Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MuPowerGradings.exists_eq_div_of_adjoin_eq_top T (Set.range i ∪ Set.range v) hV.2 ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := hS f
    rw [map_div₀]
    exact Subfield.div_mem _ (Subfield.subset_closure (hST a ha)) (Subfield.subset_closure (hST b hb))
  · exact Subfield.subset_closure (hvT a)

theorem toFun_eq_one_of_isUnitIn {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {b : K} (hb : IsUnitIn R b) : w.v b = 1 := by
  have h1 := (hc.2 b hb.1).1
  have h2 : ¬ w.v b < 1 := fun h => ((hc.2 b hb.1).2.1 h) hb
  linarith [not_lt.1 h2]

theorem isUnitIn_of_hasCenter {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {b : K} (hb : b ∈ R) (h1 : w.v b = 1) :
    IsUnitIn R b := by
  by_contra h
  have := (hc.2 b hb).2.2 h
  linarith

theorem dominates_of_hasCenter (hB : SpecLocalizationProperties vk) {w : SeminormPoint vk K} {A R R₂ : Subalgebra vk.integer K} (hR : R ∈ spec A) (hc : w.HasCenter R)
    (hc₂ : w.HasCenter R₂) (hA : A ≤ R₂) : Dominates R₂ R := by
  obtain ⟨-, hAR, hfr⟩ := hB.spec_iff.1 hR
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr x hx
    have hb1 := toFun_eq_one_of_isUnitIn hc hbu
    have hbu₂ := isUnitIn_of_hasCenter hc₂ (hA hb) hb1
    rw [div_eq_mul_inv]
    exact R₂.mul_mem (hA ha) hbu₂.2.2
  · have hlt : w.v f < 1 := (hc.2 f hf.1).2.2 hf.2
    have hx : f ∈ R₂ := by
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr f hf.1
      have hbu₂ := isUnitIn_of_hasCenter hc₂ (hA hb) (toFun_eq_one_of_isUnitIn hc hbu)
      rw [div_eq_mul_inv]
      exact R₂.mul_mem (hA ha) hbu₂.2.2
    exact ⟨hx, fun h => ((hc₂.2 f hx).2.1 hlt) h⟩

theorem dominates_map (i : K →ₐ[k] K') {R R₂ : Subalgebra vk.integer K} (h : Dominates R₂ R) :
    Dominates (R₂.map (i.restrictScalars vk.integer)) (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro g ⟨hg, hnu⟩
  obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hg
  have hfn : f ∈ nonunitsIn R := by
    refine ⟨hf, fun hu => hnu ⟨hg, by simpa using hu.2.1, ?_⟩⟩
    rw [← map_inv₀]
    exact Subalgebra.mem_map.2 ⟨_, hu.2.2, rfl⟩
  obtain ⟨hf₂, hnu₂⟩ := h.2 hfn
  refine ⟨Subalgebra.mem_map.2 ⟨f, hf₂, rfl⟩, fun hu => hnu₂ ⟨hf₂, fun h0 => hu.2.1 (by simp [h0]), ?_⟩⟩
  obtain ⟨f', hf', he⟩ := Subalgebra.mem_map.1 hu.2.2
  rw [← map_inv₀] at he
  rw [← i.injective he]
  exact hf'

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra vk.integer K} (h₁ : Dominates R₃ R₂) (h₂ : Dominates R₂ R₁) : Dominates R₃ R₁ :=
  ⟨h₂.1.trans h₁.1, fun _ hf => h₁.2 (h₂.2 hf)⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
