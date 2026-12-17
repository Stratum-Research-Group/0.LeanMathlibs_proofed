import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseSubfieldConnectedness
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower

variable {C N N₂ N' : Type u} [NormedField C] [NormedField N] [NormedField N₂] [NormedField N']
  [IsUltrametricDist N] [IsUltrametricDist N₂] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N₂] [NormedAlgebra C N']

theorem isConnected_tensorSpectrum_of_eq_of_comp_eq (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (hinj : ∀ y₁ ∈ tensorSpectrum C N₂ N', ∀ y₂ ∈ tensorSpectrum C N₂ N',
      (fun t => y₁ (tensorMapLeft f t)) = (fun t => y₂ (tensorMapLeft f t)) → y₁ = y₂)
    (h : IsConnected (tensorSpectrum C N N')) : IsConnected (tensorSpectrum C N₂ N') := by
  refine isConnected_of_isCompact_of_isPreconnected_inter_preimage (f := fun (y : N₂ ⊗[C] N' → ℝ) t => y (tensorMapLeft f t))
    (continuous_pi fun t => continuous_apply _) isCompact_tensorSpectrum ?_ h ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact comp_tensorMapLeft_mem_tensorSpectrum f hf hy
    · intro hx
      obtain ⟨y, hy, e⟩ := exists_comp_tensorMapLeft_eq hAm f hf hx
      exact ⟨y, hy, e⟩
  · intro x _
    refine Set.Subsingleton.isPreconnected ?_
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩
    exact hinj y₁ h₁ y₂ h₂ ((Set.mem_singleton_iff.mp e₁).trans (Set.mem_singleton_iff.mp e₂).symm)

theorem exists_tensorMapLeft_eq_pow_char_pow {p : ℕ} [Fact p.Prime] [CharP C p] [Nontrivial (N₂ ⊗[C] N')] (f : N →ₐ[C] N₂)
    (hp : ∀ l : N₂, ∃ m : ℕ, ∃ k : N, f k = l ^ p ^ m) (z : N₂ ⊗[C] N') :
    ∃ m : ℕ, ∃ u : N ⊗[C] N', tensorMapLeft f u = z ^ p ^ m := by
  haveI : CharP (N₂ ⊗[C] N') p :=
    charP_of_injective_algebraMap (algebraMap C (N₂ ⊗[C] N')).injective p
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul l b =>
    obtain ⟨m, k, hk⟩ := hp l
    refine ⟨m, k ⊗ₜ (b ^ p ^ m), ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, ← hk]
    simp [tensorMapLeft]
  | add z w hz hw =>
    obtain ⟨m₁, u₁, h₁⟩ := hz
    obtain ⟨m₂, u₂, h₂⟩ := hw
    refine ⟨m₁ + m₂, u₁ ^ p ^ m₂ + u₂ ^ p ^ m₁, ?_⟩
    rw [add_pow_char_pow, map_add, map_pow, map_pow, h₁, h₂, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add, add_comm m₂ m₁]

theorem eq_of_comp_tensorMapLeft_eq_of_pow_mem_range {p : ℕ} [Fact p.Prime] [CharP C p] (f : N →ₐ[C] N₂)
    (hp : ∀ l : N₂, ∃ m : ℕ, ∃ k : N, f k = l ^ p ^ m)
    {y₁ y₂ : N₂ ⊗[C] N' → ℝ} (h₁ : y₁ ∈ tensorSpectrum C N₂ N') (h₂ : y₂ ∈ tensorSpectrum C N₂ N')
    (h : (fun t => y₁ (tensorMapLeft f t)) = (fun t => y₂ (tensorMapLeft f t))) : y₁ = y₂ := by
  haveI : Nontrivial (N₂ ⊗[C] N') := ⟨⟨0, 1, fun e => by
    have := map_one_of_mem_tensorSpectrum h₁
    rw [← e, map_zero_of_mem_tensorSpectrum h₁] at this
    exact zero_ne_one this⟩⟩
  funext z
  obtain ⟨m, u, hu⟩ := exists_tensorMapLeft_eq_pow_char_pow (p := p) f hp z
  have e := congrFun h u
  simp only [hu] at e
  have pw : ∀ (y : N₂ ⊗[C] N' → ℝ) (hy : y ∈ tensorSpectrum C N₂ N') (n : ℕ), y (z ^ n) = y z ^ n := by
    intro y hy n
    induction n with
    | zero => simp [map_one_of_mem_tensorSpectrum hy]
    | succ n ih => rw [pow_succ, map_mul_of_mem_tensorSpectrum hy, ih, pow_succ]
  rw [pw y₁ h₁, pw y₂ h₂] at e
  exact (pow_left_inj₀ (apply_nonneg_of_mem_tensorSpectrum h₁ z) (apply_nonneg_of_mem_tensorSpectrum h₂ z)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp e

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
