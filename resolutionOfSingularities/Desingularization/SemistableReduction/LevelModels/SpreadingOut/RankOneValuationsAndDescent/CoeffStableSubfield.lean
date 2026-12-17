import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
namespace CoefficientStableSubfields
variable {K : Type u} [Field K]

def coeffStableSubfield {σ : Type} (τ : K →+* MvPowerSeries σ K) (L : Subfield K) : Subfield K where
  carrier := {f | ∀ d, coeff d (τ f) ∈ L}
  mul_mem' := by
    classical
    intro a b ha hb d
    show coeff d (τ (a * b)) ∈ L
    rw [map_mul, coeff_mul]
    exact L.sum_mem fun q _ => L.mul_mem (ha _) (hb _)
  one_mem' := by
    classical
    intro d
    show coeff d (τ 1) ∈ L
    rw [map_one, coeff_one]; split_ifs
    · exact L.one_mem
    · exact L.zero_mem
  add_mem' := by
    intro a b ha hb d
    show coeff d (τ (a + b)) ∈ L
    rw [map_add, map_add]; exact L.add_mem (ha d) (hb d)
  zero_mem' := by
    intro d
    show coeff d (τ 0) ∈ L
    rw [map_zero, map_zero]; exact L.zero_mem
  neg_mem' := by
    intro a ha d
    show coeff d (τ (-a)) ∈ L
    rw [map_neg, map_neg]; exact L.neg_mem (ha d)
  inv_mem' := by
    intro a ha d
    show coeff d (τ a⁻¹) ∈ L
    by_cases h0 : a = 0
    · rw [h0, inv_zero, map_zero, map_zero]; exact L.zero_mem
    · have e1 : τ a⁻¹ * τ a = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      have hc : constantCoeff (τ a) ≠ 0 := by
        intro h
        have := congrArg constantCoeff e1
        rw [map_mul, h, mul_zero, map_one] at this
        exact zero_ne_one this
      have e : τ a⁻¹ = (τ a)⁻¹ := (MvPowerSeries.eq_inv_iff_mul_eq_one hc).mpr e1
      rw [e]; exact coeff_inv_mem L ha d

theorem mem_coeffStableSubfield_iff {σ : Type} {τ : K →+* MvPowerSeries σ K} {L : Subfield K} {f : K} :
    f ∈ coeffStableSubfield τ L ↔ ∀ d, coeff d (τ f) ∈ L := Iff.rfl

end CoefficientStableSubfields
open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoefficientStableSubfields

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem extensionMapsFieldOfDefinitionToPowerSeries : ExtensionMapsFieldOfDefinitionToPowerSeries vk := by
  intro K K' _ _ _ _ σ ι _ i v ψ w τ hind hgen ⟨K₀, hK₀, hψ, hw⟩ hτi hτv
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  refine ⟨Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v),
    isFieldOfDefinition_cube vk i ι v (fun _ => 1) ⟨fun _ => Nat.one_pos, hind, hgen⟩ K₀ hK₀, fun f hf => ?_⟩
  refine mem_coeffStableSubfield_iff (τ := (τ : K' →+* MvPowerSeries σ K')).mp
    ((Subfield.closure_le (t := coeffStableSubfield (τ : K' →+* MvPowerSeries σ K') _)).mpr ?_ hf)
  rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
  · exact mem_coeffStableSubfield_iff.mpr fun d => by
      show coeff d (τ (i f)) ∈ _
      rw [hτi]; exact hψ f hf d
  · exact mem_coeffStableSubfield_iff.mpr fun d => by
      show coeff d (τ (v a)) ∈ _
      rw [hτv]; exact hw a d

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
