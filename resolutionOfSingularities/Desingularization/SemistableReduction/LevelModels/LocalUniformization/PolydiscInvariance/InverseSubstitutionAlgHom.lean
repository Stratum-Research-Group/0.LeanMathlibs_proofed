import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InverseSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {p : LocalPresentation vk K}

noncomputable def inverseSubstAlgHom (p : LocalPresentation vk K) : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K :=
  (substAlgHom (hasSubst_inverseSubst p)).restrictScalars k

theorem inverseSubstAlgHom_apply (F : MvPowerSeries (Fin p.N) K) : inverseSubstAlgHom p F = subst (inverseSubst p) F := by
  simp [inverseSubstAlgHom, substAlgHom_apply]

theorem inverseSubstAlgHom_inverseSubstAlgHom (F : MvPowerSeries (Fin p.N) K) : inverseSubstAlgHom p (inverseSubstAlgHom p F) = F := by
  rw [inverseSubstAlgHom_apply, inverseSubstAlgHom_apply, subst_inverseSubst_subst_inverseSubst]

theorem inverseSubstAlgHom_injective : Function.Injective (inverseSubstAlgHom p) := fun F G h => by
  rw [← inverseSubstAlgHom_inverseSubstAlgHom F, h, inverseSubstAlgHom_inverseSubstAlgHom]

theorem C_mem_polynomialSubalgebra (f : K) : (C f : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N) :=
  Algebra.subset_adjoin (Or.inl ⟨f, trivial, rfl⟩)

theorem X_mem_polynomialSubalgebra (i : Fin p.N) : (X i : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N) :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def commonDenominator (p : LocalPresentation vk K) : MvPowerSeries (Fin p.N) K := ∏ i, (1 + C p.T * X i)

theorem commonDenominator_mem_polynomialSubalgebra : commonDenominator p ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N) :=
  Subalgebra.prod_mem _ fun i _ => add_mem (one_mem _) (mul_mem (C_mem_polynomialSubalgebra _) (X_mem_polynomialSubalgebra i))

theorem commonDenominator_ne_zero : commonDenominator p ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp [commonDenominator, map_prod] at this

theorem commonDenominator_mul_inverseSubst_mem (i : Fin p.N) : commonDenominator p * inverseSubst p i ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N) := by
  by_cases he : p.ε i
  · have hsbi : inverseSubst p i = -X i * (1 + C p.T * X i)⁻¹ := by simp [inverseSubst, he]
    rw [hsbi, commonDenominator, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have e : (1 + C p.T * X i) * (∏ j ∈ Finset.univ.erase i, (1 + C p.T * X j)) * (-X i * (1 + C p.T * X i)⁻¹) =
        -X i * (∏ j ∈ Finset.univ.erase i, (1 + C p.T * X j)) * ((1 + C p.T * X i) * (1 + C p.T * X i)⁻¹) := by ring
    rw [e, one_add_C_mul_X_mul_inv, mul_one]
    exact mul_mem (neg_mem (X_mem_polynomialSubalgebra i))
      (Subalgebra.prod_mem _ fun j _ => add_mem (one_mem _) (mul_mem (C_mem_polynomialSubalgebra _) (X_mem_polynomialSubalgebra j)))
  · have hsbi : inverseSubst p i = -X i := by simp [inverseSubst, he]
    rw [hsbi]
    exact mul_mem commonDenominator_mem_polynomialSubalgebra (neg_mem (X_mem_polynomialSubalgebra i))

theorem exists_commonDenominator_pow_mul_mem {Q : MvPowerSeries (Fin p.N) K} (hQ : Q ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N)) :
    ∃ n : ℕ, commonDenominator p ^ n * inverseSubstAlgHom p Q ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N) := by
  induction hQ using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, -, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, inverseSubstAlgHom_apply, subst_C]
      exact C_mem_polynomialSubalgebra f
    · refine ⟨1, ?_⟩
      rw [pow_one, inverseSubstAlgHom_apply, subst_X (hasSubst_inverseSubst p)]
      exact commonDenominator_mul_inverseSubst_mem i
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, show inverseSubstAlgHom p (algebraMap vk.integer _ r) = algebraMap vk.integer _ r from
      ((inverseSubstAlgHom p).restrictScalars vk.integer).commutes r]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : commonDenominator p ^ (n + m) * inverseSubstAlgHom p (x + y) = commonDenominator p ^ m * (commonDenominator p ^ n * inverseSubstAlgHom p x) + commonDenominator p ^ n * (commonDenominator p ^ m * inverseSubstAlgHom p y) := by
      rw [map_add]; ring
    rw [e]
    exact add_mem (mul_mem (pow_mem commonDenominator_mem_polynomialSubalgebra _) hn) (mul_mem (pow_mem commonDenominator_mem_polynomialSubalgebra _) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : commonDenominator p ^ (n + m) * inverseSubstAlgHom p (x * y) = (commonDenominator p ^ n * inverseSubstAlgHom p x) * (commonDenominator p ^ m * inverseSubstAlgHom p y) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hn hm

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
