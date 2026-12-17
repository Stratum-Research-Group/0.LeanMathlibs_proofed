import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ConnectednessViaDenseRange
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness

variable {C N N₂ N' : Type u} [NormedField C] [NormedField N] [NormedField N₂] [NormedField N']
  [IsUltrametricDist N] [IsUltrametricDist N₂] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N₂] [NormedAlgebra C N']

theorem isConnected_of_residue_injective (hAm : amalgamation.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (hinj : ∀ y₁ ∈ specPair C N₂ N', ∀ y₂ ∈ specPair C N₂ N',
      (fun t => y₁ (restrictionLinear f t)) = (fun t => y₂ (restrictionLinear f t)) → y₁ = y₂)
    (h : _root_.IsConnected (specPair C N N')) : _root_.IsConnected (specPair C N₂ N') := by
  refine isConnected_of_fibers (f := fun (y : N₂ ⊗[C] N' → ℝ) t => y (restrictionLinear f t))
    (continuous_pi fun t => continuous_apply _) isCompact_spectralNorm ?_ h ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact restrict_mem f hf hy
    · intro hx
      obtain ⟨y, hy, e⟩ := restrict_surjective hAm f hf hx
      exact ⟨y, hy, e⟩
  · intro x _
    refine Set.Subsingleton.isPreconnected ?_
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩
    exact hinj y₁ h₁ y₂ h₂
      ((Set.mem_singleton_iff.mp e₁).trans (Set.mem_singleton_iff.mp e₂).symm)

theorem frobenius_range {p : ℕ} [Fact p.Prime] [CharP C p] [Nontrivial (N₂ ⊗[C] N')] (f : N →ₐ[C] N₂)
    (hp : ∀ l : N₂, ∃ m : ℕ, ∃ k : N, f k = l ^ p ^ m) (z : N₂ ⊗[C] N') :
    ∃ m : ℕ, ∃ u : N ⊗[C] N', restrictionLinear f u = z ^ p ^ m := by
  haveI : CharP (N₂ ⊗[C] N') p :=
    charP_of_injective_algebraMap (algebraMap C (N₂ ⊗[C] N')).injective p
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul l b =>
    obtain ⟨m, k, hk⟩ := hp l
    refine ⟨m, k ⊗ₜ (b ^ p ^ m), ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, ← hk]
    simp [restrictionLinear]
  | add z w hz hw =>
    obtain ⟨m₁, u₁, h₁⟩ := hz
    obtain ⟨m₂, u₂, h₂⟩ := hw
    refine ⟨m₁ + m₂, u₁ ^ p ^ m₂ + u₂ ^ p ^ m₁, ?_⟩
    rw [add_pow_char_pow, map_add, map_pow, map_pow, h₁, h₂, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add, add_comm m₂ m₁]

theorem residue_injective_of_inseparable {p : ℕ} [Fact p.Prime] [CharP C p] (f : N →ₐ[C] N₂)
    (hp : ∀ l : N₂, ∃ m : ℕ, ∃ k : N, f k = l ^ p ^ m)
    {y₁ y₂ : N₂ ⊗[C] N' → ℝ} (h₁ : y₁ ∈ specPair C N₂ N') (h₂ : y₂ ∈ specPair C N₂ N')
    (h : (fun t => y₁ (restrictionLinear f t)) = (fun t => y₂ (restrictionLinear f t))) : y₁ = y₂ := by
  haveI : Nontrivial (N₂ ⊗[C] N') := ⟨⟨0, 1, fun e => by
    have h1 := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_one h₁
    rw [← e, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_zero h₁] at h1
    exact zero_ne_one h1⟩⟩
  funext z
  obtain ⟨m, u, hu⟩ := frobenius_range (p := p) f hp z
  have e := congrFun h u
  simp only [hu] at e
  have pw : ∀ (y : N₂ ⊗[C] N' → ℝ) (hy : y ∈ specPair C N₂ N') (n : ℕ), y (z ^ n) = y z ^ n := by
    intro y hy n
    induction n with
    | zero => simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_one hy]
    | succ n ih => rw [pow_succ, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_mul hy, ih, pow_succ]
  rw [pw y₁ h₁, pw y₂ h₂] at e
  exact (pow_left_inj₀ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_nonneg h₁ z) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_nonneg h₂ z)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp e

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
