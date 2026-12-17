import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ZeroLocusApproximation
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {C L M N' : Type u} [NormedField C] [NormedField L] [NormedField M] [NormedField N']
  [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N']
  [NormedAlgebra C L] [NormedAlgebra C M] [NormedAlgebra C N']

omit [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N'] in
theorem exists_approx (f : L →ₐ[C] M) (hd : DenseRange f) (t : M ⊗[C] N') {ε : ℝ} (hε : 0 < ε) :
    ∃ t', ∀ y ∈ specPair C M N', y (t - restrictionLinear f t') ≤ ε := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun y hy => by simp [spectralNorm_zero hy, hε.le]⟩
  | tmul m n =>
    have hpos : 0 < ε / (‖n‖ + 1) := div_pos hε (by positivity)
    obtain ⟨l, hl⟩ := hd.exists_dist_lt m hpos
    rw [dist_eq_norm] at hl
    refine ⟨l ⊗ₜ n, fun y hy => ?_⟩
    rw [show m ⊗ₜ[C] n - restrictionLinear f (l ⊗ₜ n) = (m - f l) ⊗ₜ n by simp [restrictionLinear, TensorProduct.sub_tmul],
      spectralNorm_tmul hy]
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
    rw [show s + t - restrictionLinear f (s' + t') = (s - restrictionLinear f s') + (t - restrictionLinear f t') by rw [map_add]; abel]
    exact (spectralNorm_add hy _ _).trans (max_le (hs' y hy) (ht' y hy))

omit [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N'] in
theorem restrict_injOn (f : L →ₐ[C] M) (hd : DenseRange f) {y₁ y₂ : M ⊗[C] N' → ℝ}
    (h₁ : y₁ ∈ specPair C M N') (h₂ : y₂ ∈ specPair C M N')
    (h : (fun t => y₁ (restrictionLinear f t)) = (fun t => y₂ (restrictionLinear f t))) : y₁ = y₂ := by
  have key : ∀ {y y' : M ⊗[C] N' → ℝ}, y ∈ specPair C M N' → y' ∈ specPair C M N' →
      (fun t => y (restrictionLinear f t)) = (fun t => y' (restrictionLinear f t)) → ∀ t, y t ≤ y' t := by
    intro y y' hy hy' hyy t
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨t', ht'⟩ := exists_approx f hd t (half_pos hε)
    have e : y (restrictionLinear f t') = y' (restrictionLinear f t') := congrFun hyy t'
    have a1 : y t ≤ max (y (restrictionLinear f t')) (y (t - restrictionLinear f t')) := spectralNorm_sub_le hy t _
    have a2 : y' (restrictionLinear f t') ≤ max (y' t) (y' (restrictionLinear f t' - t)) := spectralNorm_sub_le hy' _ t
    rw [← neg_sub, spectralNorm_neg hy'] at a2
    have b1 := ht' y hy
    have b2 := ht' y' hy'
    have := spectralNorm_nonneg hy' t
    rcases le_total (y (restrictionLinear f t')) (y (t - restrictionLinear f t')) with h | h
    · rw [max_eq_right h] at a1; linarith
    · rw [max_eq_left h] at a1
      rcases le_total (y' t) (y' (t - restrictionLinear f t')) with h' | h'
      · rw [max_eq_right h'] at a2; linarith
      · rw [max_eq_left h'] at a2; linarith
  funext t
  exact le_antisymm (key h₁ h₂ h t) (key h₂ h₁ h.symm t)

theorem isConnectedAt_of_dense (hAm : amalgamation.{u}) (f : L →ₐ[C] M) (hf : ∀ a, ‖f a‖ = ‖a‖) (hd : DenseRange f)
    (h : IsConnectedAt C L) : IsConnectedAt C M := by
  intro N' _ _ _
  refine isConnected_of_fibers (f := fun y : M ⊗[C] N' → ℝ => fun t => y (restrictionLinear f t))
    (continuous_pi fun t => continuous_apply _) isCompact_spectralNorm ?_ (h N') ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact restrict_mem f hf hy
    · intro hx; obtain ⟨y, hy, e⟩ := restrict_surjective hAm f hf hx; exact ⟨y, hy, e⟩
  · intro x _
    refine Set.Subsingleton.isPreconnected ?_
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩
    exact restrict_injOn f hd h₁ h₂ ((Set.mem_singleton_iff.1 e₁).trans (Set.mem_singleton_iff.1 e₂).symm)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
