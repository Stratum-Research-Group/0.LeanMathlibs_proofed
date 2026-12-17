import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.FractionSubalgebraScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeLogBlowupDeformation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem closure_eq_top_of_adjoin_eq_top {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
    (i : K →ₐ[k] K') (v : ι → K') (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    {C0 : Subalgebra vk.integer K} (hC0 : IsFractionSubalgebra C0) {A : Subalgebra vk.integer K'} (hiA : ∀ c ∈ C0, i c ∈ A)
    (hvA : ∀ b, v b ∈ A) : Subfield.closure (A : Set K') = ⊤ := by
  have hk : ∀ r : k, algebraMap k K' r ∈ Subfield.closure (A : Set K') := by
    intro r
    rcases le_total (vk r) 1 with h | h
    · exact Subfield.subset_closure (A.algebraMap_mem (⟨r, (Valuation.mem_integer_iff _ _).mpr h⟩ : vk.integer))
    · have h' : vk r⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
      have h2 := inv_mem (Subfield.subset_closure
        (A.algebraMap_mem (⟨r⁻¹, (Valuation.mem_integer_iff _ _).mpr h'⟩ : vk.integer)))
      have e : algebraMap k K' r = (algebraMap k K' r⁻¹)⁻¹ := by rw [map_inv₀, inv_inv]
      rw [e]; exact h2
  let E : IntermediateField k K' := (Subfield.closure (A : Set K')).toIntermediateField hk
  have hsub : Set.range i ∪ Set.range v ⊆ (Subfield.closure (A : Set K') : Set K') := by
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, b, hb, _, rfl⟩ := hC0 f
      rw [map_div₀]
      exact div_mem (Subfield.subset_closure (hiA a ha)) (Subfield.subset_closure (hiA b hb))
    · exact Subfield.subset_closure (hvA b)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ E :=
    IntermediateField.adjoin_le_iff.2 hsub
  rw [hgen] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K'))

theorem isLocalizationOf_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    {C y : Subalgebra vk.integer K} (h : IsLocalizationOf C y) : IsLocalizationOf (C.map (i.restrictScalars vk.integer)) (y.map (i.restrictScalars vk.integer)) := by
  refine ⟨Subalgebra.map_mono h.1, fun x' hx' => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hx'
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := h.2 x hx
  refine ⟨i a, Subalgebra.mem_map.2 ⟨a, ha, rfl⟩, i b, Subalgebra.mem_map.2 ⟨b, hb, rfl⟩,
    ⟨Subalgebra.mem_map.2 ⟨b, hu.1, rfl⟩, (map_ne_zero i).2 hu.2.1, ?_⟩, map_div₀ i a b⟩
  rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨b⁻¹, hu.2.2, rfl⟩

variable {K : Type u} [Field K] [Algebra k K]

theorem scalesByUnit_of_ideal_eq_span_singleton (hK : CoeffPreservationProperties vk) {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {R R' : Subalgebra vk.integer K} {πR : Set K} {g m : K}
    (hτ : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hR : IsPoint R) (hkeep : MapsCoeffsInto τ (R : Set K)) (hπ : πR = span R {g}) (_hg : g ∈ R)
    (hg0 : g ≠ 0) (hsc : ScalesByUnit (R' : Set K) τ g) (hR'R : R' ≤ R) (hmR : m ∈ R) (_hm0 : m ≠ 0)
    (hmπ : πR ⊆ radical R {m}) : ScalesByUnit (R : Set K) τ m :=
  BallFamilies.ScalesByUnit.scalesByUnit_of_mem_radical hK τ hτ hlev hR hkeep hmR hg0 (BallFamilies.ScalesByUnit.scalesByUnit_mono (fun _ hx => hR'R hx) hsc)
    (hmπ (by rw [hπ]; exact subset_span _ _ rfl))

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeLogBlowupDeformation
