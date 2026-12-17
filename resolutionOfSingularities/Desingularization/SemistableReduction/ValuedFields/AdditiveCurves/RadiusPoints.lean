import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TypeTwoConnectedness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OpenFiniteness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Amalgamation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormedSubalgebraClosure
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TypeTwoPoints
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] {a : N} {hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q}
  {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem le_radiusPoint (hx : x ∈ specPair C N N') (hr : 0 ≤ r) (z : N ⊗[C] N') : x z ≤ rationalPoint a hN x r z := by
  obtain ⟨hv, -⟩ := isSeminorm_of_mem hx
  have e := congrArg x (radius_spec a hN z)
  rw [hx.1, eval_embedding_map a hx] at e
  have hq := norm_pos_iff.mpr (rationalRadius_ne a hN z)
  have hG := le_diskNorm (ι := inclusion (C := C) (N' := N') a) hv hr (residueFieldMap a hN z) 0
  rw [hasseDeriv_zero, pow_zero, mul_one] at hG
  simp only [LinearMap.id_apply] at hG
  rw [rationalPoint, le_div_iff₀ hq, e]
  exact hG

end

section
variable {C L M N' : Type u} [NormedField C] [NormedField L] [NormedField M] [NormedField N']
  [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N']
  [NormedAlgebra C L] [NormedAlgebra C M] [NormedAlgebra C N']

theorem exists_max_extension (f : L →ₐ[C] M) (hf : ∀ a, ‖f a‖ = ‖a‖) (hd : DenseRange f)
    {η : M ⊗[C] N' → ℝ} (hη : η ∈ specPair C M N')
    (h : ∀ x ∈ specPair C L N', ∀ t, x t ≤ η (restrictionLinear f t)) :
    ∀ y ∈ specPair C M N', ∀ t, y t ≤ η t := by
  intro y hy t
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t', ht'⟩ := exists_approx f hd t hε
  have a1 : y t ≤ max (y (restrictionLinear f t')) (y (t - restrictionLinear f t')) := spectralNorm_sub_le hy t _
  have a2 : η (restrictionLinear f t') ≤ max (η t) (η (restrictionLinear f t' - t)) := spectralNorm_sub_le hη _ t
  rw [← neg_sub, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_neg hη] at a2
  have b1 := ht' y hy
  have b2 := ht' η hη
  have c := h _ (restrict_mem f hf hy) t'
  have := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_nonneg hη t
  rcases le_max_iff.mp a1 with h1 | h1 <;> rcases le_max_iff.mp a2 with h2 | h2 <;> linarith

end

section
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]

theorem mem_nhds_of_injOn {Z : Set α} (hZ : IsCompact Z) (f : α → β) (hf : Continuous f)
    (hinj : Set.InjOn f Z) {U : Set α} (hU : IsOpen U) {z₀ : α} (hz₀ : z₀ ∈ Z) (hzU : z₀ ∈ U) :
    ∃ V : Set β, IsOpen V ∧ f z₀ ∈ V ∧ ∀ z ∈ Z, f z ∈ V → z ∈ U := by
  refine ⟨(f '' (Z \ U))ᶜ, ((hZ.diff hU).image hf).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨w, ⟨hwZ, hwU⟩, e⟩
    exact hwU (hinj hwZ hz₀ e ▸ hzU)
  · intro z hz hV
    by_contra hn
    exact hV ⟨z, ⟨hz, hn⟩, rfl⟩

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TypeTwoPoints
