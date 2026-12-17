import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AdjoinFinsetSpectrum
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C L M N' : Type u} [NormedField C] [NormedField L] [NormedField M] [NormedField N']
  [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N']
  [NormedAlgebra C L] [NormedAlgebra C M] [NormedAlgebra C N']

omit [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N'] in
theorem exists_tensorMapLeft_close_of_denseRange (f : L →ₐ[C] M) (hd : DenseRange f) (t : M ⊗[C] N') {ε : ℝ} (hε : 0 < ε) :
    ∃ t', ∀ y ∈ tensorSpectrum C M N', y (t - tensorMapLeft f t') ≤ ε := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun y hy => by simp [map_zero_of_mem_tensorSpectrum hy, hε.le]⟩
  | tmul m n =>
    obtain ⟨l, hl⟩ : ∃ l, ‖m - f l‖ < ε / (‖n‖ + 1) := by
      have hpos : 0 < ε / (‖n‖ + 1) := div_pos hε (by positivity)
      obtain ⟨l, hl⟩ := hd.exists_dist_lt m hpos
      exact ⟨l, by rw [← dist_eq_norm]; exact hl⟩
    refine ⟨l ⊗ₜ n, fun y hy => ?_⟩
    rw [show m ⊗ₜ[C] n - tensorMapLeft f (l ⊗ₜ n) = (m - f l) ⊗ₜ n by simp [tensorMapLeft, TensorProduct.sub_tmul],
      apply_tmul_of_mem_tensorSpectrum hy]
    have h1 : ‖m - f l‖ * ‖n‖ ≤ ε / (‖n‖ + 1) * ‖n‖ :=
      mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)
    have h2 : ε / (‖n‖ + 1) * ‖n‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg n]
    linarith
  | add s t hs ht =>
    obtain ⟨s', hs'⟩ := hs
    obtain ⟨t', ht'⟩ := ht
    refine ⟨s' + t', fun y hy => ?_⟩
    rw [show s + t - tensorMapLeft f (s' + t') = (s - tensorMapLeft f s') + (t - tensorMapLeft f t') by rw [map_add]; abel]
    exact (map_add_le_of_mem_tensorSpectrum hy _ _).trans (max_le (hs' y hy) (ht' y hy))

omit [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N'] in
theorem eq_of_comp_tensorMapLeft_eq_of_denseRange (f : L →ₐ[C] M) (hd : DenseRange f) {y₁ y₂ : M ⊗[C] N' → ℝ}
    (h₁ : y₁ ∈ tensorSpectrum C M N') (h₂ : y₂ ∈ tensorSpectrum C M N')
    (h : (fun t => y₁ (tensorMapLeft f t)) = (fun t => y₂ (tensorMapLeft f t))) : y₁ = y₂ := by
  have key : ∀ {y y' : M ⊗[C] N' → ℝ}, y ∈ tensorSpectrum C M N' → y' ∈ tensorSpectrum C M N' →
      (fun t => y (tensorMapLeft f t)) = (fun t => y' (tensorMapLeft f t)) → ∀ t, y t ≤ y' t := by
    intro y y' hy hy' hyy t
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨t', ht'⟩ := exists_tensorMapLeft_close_of_denseRange f hd t (half_pos hε)
    have e : y (tensorMapLeft f t') = y' (tensorMapLeft f t') := congrFun hyy t'
    have a1 : y t ≤ max (y (tensorMapLeft f t')) (y (t - tensorMapLeft f t')) := apply_le_max_sub_of_mem_tensorSpectrum hy t _
    have a2 : y' (tensorMapLeft f t') ≤ max (y' t) (y' (tensorMapLeft f t' - t)) := apply_le_max_sub_of_mem_tensorSpectrum hy' _ t
    rw [← neg_sub, map_neg_of_mem_tensorSpectrum hy'] at a2
    have b1 := ht' y hy
    have b2 := ht' y' hy'
    have := apply_nonneg_of_mem_tensorSpectrum hy' t
    rcases le_total (y (tensorMapLeft f t')) (y (t - tensorMapLeft f t')) with h | h
    · rw [max_eq_right h] at a1; linarith
    · rw [max_eq_left h] at a1
      rcases le_total (y' t) (y' (t - tensorMapLeft f t')) with h' | h'
      · rw [max_eq_right h'] at a2; linarith
      · rw [max_eq_left h'] at a2; linarith
  funext t
  exact le_antisymm (key h₁ h₂ h t) (key h₂ h₁ h.symm t)

theorem isConnectedTensorSpectrum_of_denseRange (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : L →ₐ[C] M) (hf : ∀ a, ‖f a‖ = ‖a‖) (hd : DenseRange f)
    (h : IsConnectedTensorSpectrum C L) : IsConnectedTensorSpectrum C M := by
  intro N' _ _ _
  refine isConnected_of_isCompact_of_isPreconnected_inter_preimage (f := fun y : M ⊗[C] N' → ℝ => fun t => y (tensorMapLeft f t))
    (continuous_pi fun t => continuous_apply _) isCompact_tensorSpectrum ?_ (h N') ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact comp_tensorMapLeft_mem_tensorSpectrum f hf hy
    · intro hx; obtain ⟨y, hy, e⟩ := exists_comp_tensorMapLeft_eq hAm f hf hx; exact ⟨y, hy, e⟩
  · intro x _
    refine Set.Subsingleton.isPreconnected ?_
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩
    exact eq_of_comp_tensorMapLeft_eq_of_denseRange f hd h₁ h₂ ((Set.mem_singleton_iff.1 e₁).trans (Set.mem_singleton_iff.1 e₂).symm)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
