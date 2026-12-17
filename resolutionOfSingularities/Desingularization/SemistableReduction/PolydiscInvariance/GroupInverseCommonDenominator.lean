import Desingularization.SemistableReduction.PolydiscInvariance.GroupInverseSubstitution
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.Henselization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries Desingularization.SemistableReduction.BallFamilies.FlattenSeries
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : LocalPresentation k K}

noncomputable def groupInverseSubstAlgHom (p : LocalPresentation k K) : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K :=
  (substAlgHom (hasSubst_groupInverseSubst p)).restrictScalars k

theorem groupInverseSubstAlgHom_apply (F : MvPowerSeries (Fin p.N) K) : groupInverseSubstAlgHom p F = subst (groupInverseSubst p) F := by
  simp [groupInverseSubstAlgHom, substAlgHom_apply]

theorem groupInverseSubstAlgHom_groupInverseSubstAlgHom (F : MvPowerSeries (Fin p.N) K) : groupInverseSubstAlgHom p (groupInverseSubstAlgHom p F) = F := by
  rw [groupInverseSubstAlgHom_apply, groupInverseSubstAlgHom_apply, subst_groupInverseSubst_subst]

theorem groupInverseSubstAlgHom_injective : Function.Injective (groupInverseSubstAlgHom p) := fun F G h => by
  rw [← groupInverseSubstAlgHom_groupInverseSubstAlgHom F, h, groupInverseSubstAlgHom_groupInverseSubstAlgHom]

theorem C_mem_polynomialSubalgebra (f : K) : (C f : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N) :=
  Algebra.subset_adjoin (Or.inl ⟨f, trivial, rfl⟩)

theorem X_mem_polynomialSubalgebra (i : Fin p.N) : (X i : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N) :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def commonDenominator (p : LocalPresentation k K) : MvPowerSeries (Fin p.N) K := ∏ i, (1 + C p.T * X i)

theorem commonDenominator_mem_polynomialSubalgebra : commonDenominator p ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N) :=
  Subalgebra.prod_mem _ fun i _ => add_mem (one_mem _) (mul_mem (C_mem_polynomialSubalgebra _) (X_mem_polynomialSubalgebra i))

theorem commonDenominator_ne_zero : commonDenominator p ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp [commonDenominator, map_prod] at this

theorem commonDenominator_mul_groupInverseSubst_mem (i : Fin p.N) : commonDenominator p * groupInverseSubst p i ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N) := by
  by_cases he : p.ε i
  · have hsbi : groupInverseSubst p i = -X i * (1 + C p.T * X i)⁻¹ := by simp [groupInverseSubst, he]
    rw [hsbi, commonDenominator, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have e : (1 + C p.T * X i) * (∏ j ∈ Finset.univ.erase i, (1 + C p.T * X j)) * (-X i * (1 + C p.T * X i)⁻¹) =
        -X i * (∏ j ∈ Finset.univ.erase i, (1 + C p.T * X j)) * ((1 + C p.T * X i) * (1 + C p.T * X i)⁻¹) := by ring
    rw [e, one_add_C_mul_X_mul_inv, mul_one]
    exact mul_mem (neg_mem (X_mem_polynomialSubalgebra i))
      (Subalgebra.prod_mem _ fun j _ => add_mem (one_mem _) (mul_mem (C_mem_polynomialSubalgebra _) (X_mem_polynomialSubalgebra j)))
  · have hsbi : groupInverseSubst p i = -X i := by simp [groupInverseSubst, he]
    rw [hsbi]
    exact mul_mem commonDenominator_mem_polynomialSubalgebra (neg_mem (X_mem_polynomialSubalgebra i))

theorem exists_commonDenominator_pow_mul_mem {Q : MvPowerSeries (Fin p.N) K} (hQ : Q ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N)) :
    ∃ n : ℕ, commonDenominator p ^ n * groupInverseSubstAlgHom p Q ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N) := by
  induction hQ using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, -, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, groupInverseSubstAlgHom_apply, subst_C]
      exact C_mem_polynomialSubalgebra f
    · refine ⟨1, ?_⟩
      rw [pow_one, groupInverseSubstAlgHom_apply, subst_X (hasSubst_groupInverseSubst p)]
      exact commonDenominator_mul_groupInverseSubst_mem i
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : commonDenominator p ^ (n + m) * groupInverseSubstAlgHom p (x + y) = commonDenominator p ^ m * (commonDenominator p ^ n * groupInverseSubstAlgHom p x) + commonDenominator p ^ n * (commonDenominator p ^ m * groupInverseSubstAlgHom p y) := by
      rw [map_add]; ring
    rw [e]
    exact add_mem (mul_mem (pow_mem commonDenominator_mem_polynomialSubalgebra _) hn) (mul_mem (pow_mem commonDenominator_mem_polynomialSubalgebra _) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : commonDenominator p ^ (n + m) * groupInverseSubstAlgHom p (x * y) = (commonDenominator p ^ n * groupInverseSubstAlgHom p x) * (commonDenominator p ^ m * groupInverseSubstAlgHom p y) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hn hm

end Desingularization.SemistableReduction.CubeTranslations.Henselization
