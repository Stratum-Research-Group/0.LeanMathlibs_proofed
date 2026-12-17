import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.DeterminantCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorProductIsStable
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_eq_sum_mul_of_mem_nonunitsIn {ξ : Subalgebra vk.integer K} {c : ℕ} {y : Fin c → K} (hy : nonunitsIn ξ = span ξ (Set.range y))
    {f : K} (hf : f ∈ nonunitsIn ξ) : ∃ g : Fin c → ξ, f = ∑ l, (g l : K) * y l := by
  rw [hy] at hf
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ξ).1 hf
  exact ⟨g, by rw [← hg]; rfl⟩

theorem mem_nonunitsIn_of_span_eq {ξ : Subalgebra vk.integer K} {c : ℕ} {y : Fin c → K} (hy : nonunitsIn ξ = span ξ (Set.range y))
    (i : Fin c) : y i ∈ nonunitsIn ξ := by
  rw [hy]; exact Submodule.subset_span ⟨i, rfl⟩

theorem exists_coeff_eq_sum_mul_generators {ξ : Subalgebra vk.integer K} {σ : Type} {c : ℕ} {y : Fin c → K} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hy : nonunitsIn ξ = span ξ (Set.range y)) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hN : ∀ f ∈ nonunitsIn ξ, HasCoeffsIn (nonunitsIn ξ) (τ f)) :
    ∃ U : (σ →₀ ℕ) → Fin c → Fin c → ξ, (∀ e i, coeff e (τ (y i)) = ∑ l, (U e i l : K) * y l) ∧
      ∀ i l, U 0 i l = if i = l then 1 else 0 := by
  classical
  have : ∀ e i, ∃ g : Fin c → ξ, coeff e (τ (y i)) = ∑ l, (g l : K) * y l ∧
      (e = 0 → ∀ l, g l = if i = l then 1 else 0) := by
    intro e i
    by_cases he : e = 0
    · refine ⟨fun l => if i = l then 1 else 0, ?_, fun _ _ => rfl⟩
      subst he
      rw [coeff_zero_eq_constantCoeff_apply, h0]
      simp [apply_ite (fun x : ξ => (x : K))]
    · obtain ⟨g, hg⟩ := exists_eq_sum_mul_of_mem_nonunitsIn hy (hN _ (mem_nonunitsIn_of_span_eq hy i) e)
      exact ⟨g, hg, fun h => absurd h he⟩
  choose U hU using this
  exact ⟨U, fun e i => (hU e i).1, fun i l => (hU 0 i).2 rfl l⟩

open Classical in
noncomputable def expansionCoeffInGenerators {ξ : Subalgebra vk.integer K} {σ : Type} {c : ℕ} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hξ : ∀ (f : ξ) d, coeff d (τ f) ∈ ξ) (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) (g : Fin c → ξ)
    (e : σ →₀ ℕ) (l : Fin c) : ξ :=
  ∑ j, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, (⟨coeff p.1 (τ (g j)), hξ (g j) p.1⟩ : ξ) * U p.2 j l

theorem coeff_sum_mul_eq_sum_expansionCoeffInGenerators {ξ : Subalgebra vk.integer K} {σ : Type} {c : ℕ} {y : Fin c → K}
    (τ : K →ₐ[k] MvPowerSeries σ K) (hξ : ∀ (f : ξ) d, coeff d (τ f) ∈ ξ)
    (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) (hU : ∀ e i, coeff e (τ (y i)) = ∑ l, (U e i l : K) * y l)
    (g : Fin c → ξ) (e : σ →₀ ℕ) :
    coeff e (τ (∑ j, (g j : K) * y j)) = ∑ l, (expansionCoeffInGenerators τ hξ U g e l : K) * y l := by
  classical
  simp only [expansionCoeffInGenerators, map_sum, map_mul, coeff_mul, hU, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_comm

noncomputable def residueCoeffMatrix {ξ : Subalgebra vk.integer K} {σ : Type} {c : ℕ} (ρ : ξ →ₐ[vk.integer] K')
    (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) : Matrix (Fin c) (Fin c) (MvPowerSeries σ K') :=
  Matrix.of fun j l => (fun e => ρ (U e j l) : MvPowerSeries σ K')

theorem coeff_residueCoeffMatrix {ξ : Subalgebra vk.integer K} {σ : Type} {c : ℕ} (ρ : ξ →ₐ[vk.integer] K')
    (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) (e j l) : coeff e (residueCoeffMatrix ρ U j l) = ρ (U e j l) := rfl

theorem map_expansionCoeffInGenerators {ξ : Subalgebra vk.integer K} {σ : Type} {c : ℕ} (τ : K →ₐ[k] MvPowerSeries σ K)
    (τ' : K' →ₐ[k] MvPowerSeries σ K') (ρ : ξ →ₐ[vk.integer] K') (hξ : ∀ (f : ξ) d, coeff d (τ f) ∈ ξ)
    (hρ : ∀ (f : ξ) d, coeff d (τ' (ρ f)) = ρ ⟨_, hξ f d⟩)
    (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) (g : Fin c → ξ) (e l) :
    ρ (expansionCoeffInGenerators τ hξ U g e l) = coeff e (∑ j, τ' (ρ (g j)) * residueCoeffMatrix ρ U j l) := by
  classical
  simp only [expansionCoeffInGenerators, map_sum, map_mul, coeff_mul, coeff_residueCoeffMatrix, hρ]

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorProductIsStable
