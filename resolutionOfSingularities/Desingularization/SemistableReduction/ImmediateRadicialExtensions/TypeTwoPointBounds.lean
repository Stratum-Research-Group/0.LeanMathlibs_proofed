import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConnectedSpectrumSimpleAlgebraic
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumRestriction
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.Amalgamation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RelativeAlgebraicClosure
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TypeTwoPoints
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension Desingularization.NonarchimedeanAnalysis.DiscSeminorms

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] {a : N} {hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q}
  {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem le_pointAtRadius (hx : x ∈ tensorSpectrum C N N') (hr : 0 ≤ r) (z : N ⊗[C] N') : x z ≤ pointAtRadius a hN x r z := by
  obtain ⟨hv, -⟩ := seminorm_of_mem_tensorSpectrum hx
  have e := congrArg x (mul_evalTensor_reprDenominator a hN z)
  rw [hx.1, apply_evalTensor_map a hx] at e
  have hq := norm_pos_iff.mpr (aeval_reprDenominator_ne_zero a hN z)
  have hG := Desingularization.NonarchimedeanAnalysis.DiscSeminorms.hasseDeriv_mul_pow_le_seminormOfRadius (ι := evalTensor (C := C) (N' := N') a) hv hr (reprNumerator a hN z) 0
  rw [hasseDeriv_zero, pow_zero, mul_one] at hG
  simp only [LinearMap.id_apply] at hG
  rw [pointAtRadius, le_div_iff₀ hq, e]
  exact hG

end

section
variable {C L M N' : Type u} [NormedField C] [NormedField L] [NormedField M] [NormedField N']
  [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N']
  [NormedAlgebra C L] [NormedAlgebra C M] [NormedAlgebra C N']

theorem le_of_forall_le_tensorMapLeft_of_denseRange (f : L →ₐ[C] M) (hf : ∀ a, ‖f a‖ = ‖a‖) (hd : DenseRange f)
    {η : M ⊗[C] N' → ℝ} (hη : η ∈ tensorSpectrum C M N')
    (h : ∀ x ∈ tensorSpectrum C L N', ∀ t, x t ≤ η (tensorMapLeft f t)) :
    ∀ y ∈ tensorSpectrum C M N', ∀ t, y t ≤ η t := by
  intro y hy t
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t', ht'⟩ := exists_tensorMapLeft_close_of_denseRange f hd t hε
  have a1 : y t ≤ max (y (tensorMapLeft f t')) (y (t - tensorMapLeft f t')) := apply_le_max_sub_of_mem_tensorSpectrum hy t _
  have a2 : η (tensorMapLeft f t') ≤ max (η t) (η (tensorMapLeft f t' - t)) := apply_le_max_sub_of_mem_tensorSpectrum hη _ t
  rw [← neg_sub, map_neg_of_mem_tensorSpectrum hη] at a2
  have b1 := ht' y hy
  have b2 := ht' η hη
  have c := h _ (comp_tensorMapLeft_mem_tensorSpectrum f hf hy) t'
  have := apply_nonneg_of_mem_tensorSpectrum hη t
  rcases le_max_iff.mp a1 with h1 | h1 <;> rcases le_max_iff.mp a2 with h2 | h2 <;> linarith

end

section
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]

theorem exists_isOpen_preimage_subset_of_injOn {Z : Set α} (hZ : IsCompact Z) (f : α → β) (hf : Continuous f)
    (hinj : Set.InjOn f Z) {U : Set α} (hU : IsOpen U) {z₀ : α} (hz₀ : z₀ ∈ Z) (hzU : z₀ ∈ U) :
    ∃ V : Set β, IsOpen V ∧ f z₀ ∈ V ∧ ∀ z ∈ Z, f z ∈ V → z ∈ U := by
  refine ⟨(f '' (Z \ U))ᶜ, ((hZ.diff hU).image hf).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨w, ⟨hwZ, hwU⟩, e⟩
    exact hwU (hinj hwZ hz₀ e ▸ hzU)
  · intro z hz hV
    by_contra hn
    exact hV ⟨z, ⟨hz, hn⟩, rfl⟩

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.TypeTwoPoints
