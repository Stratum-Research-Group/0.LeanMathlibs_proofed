import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ModUniformizerHom
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TorsorMapInverseGraded
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

universe u w

namespace TorsorGrading

open MvPolynomial

section
variable {A : Type w} [CommRing A] {W : Type} [AddCommGroup W] {H : W → AddSubgroup A} {σ : Type}
  (hmul : ∀ w₁ w₂ x y, x ∈ H w₁ → y ∈ H w₂ → x * y ∈ H (w₁ + w₂)) {h : MvPolynomial σ A} (hh : HasCoeffsOfWeight H 0 h)
  (h0 : constantCoeff h = 1)
include hmul hh h0

theorem hasWeightInLocalization_prod {ι : Type*} (s : Finset ι) (c : ι → W) (f : ι → Localization.Away h) (hf : ∀ i ∈ s, HasWeightInLocalization H h (c i) (f i)) :
    HasWeightInLocalization H h (∑ i ∈ s, c i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeightInLocalization_one hmul hh h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasWeightInLocalization_mul hmul hh h0 (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exists_prod_inv_hasWeightInLocalization {ι : Type*} (s : Finset ι) (c : ι → W) (f : ι → Localization.Away h)
    (hf : ∀ i ∈ s, ∃ y', f i * y' = 1 ∧ HasWeightInLocalization H h (c i) y') :
    ∃ Y, (∏ i ∈ s, f i) * Y = 1 ∧ HasWeightInLocalization H h (∑ i ∈ s, c i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simpa using hasWeightInLocalization_one hmul hh h0⟩
  | insert a s ha ih =>
    obtain ⟨Y, hY, hYT⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨y', hy', hy'T⟩ := hf a (Finset.mem_insert_self a s)
    refine ⟨y' * Y, ?_, ?_⟩
    · rw [Finset.prod_insert ha]
      linear_combination (Y * (∏ i ∈ s, f i)) * hy' + hY
    · rw [Finset.sum_insert ha]
      exact hasWeightInLocalization_mul hmul hh h0 hy'T hYT

end

end TorsorGrading

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
