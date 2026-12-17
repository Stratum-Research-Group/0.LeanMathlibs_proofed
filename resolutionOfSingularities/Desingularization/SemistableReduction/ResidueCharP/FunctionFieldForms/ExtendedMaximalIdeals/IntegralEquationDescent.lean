import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.UniformizerFormFactorization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_pow_eq_sum_of_isIntegral (A : Subalgebra g.vE.integer K) (f : K) (hf : IsIntegral A f) :
    ∃ (m : ℕ) (a : ℕ → K), (∀ i, a i ∈ A) ∧ f ^ m = ∑ i ∈ Finset.range m, a i * f ^ i := by
  obtain ⟨p, hp, h⟩ := hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at h
  refine ⟨p.natDegree, fun i => -(p.coeff i : K), fun i => neg_mem (p.coeff i).2, ?_⟩
  simp only [neg_mul, Finset.sum_neg_distrib]
  have h2 : ∑ x ∈ Finset.range p.natDegree, (algebraMap A K) (p.coeff x) * f ^ x =
      ∑ x ∈ Finset.range p.natDegree, (p.coeff x : K) * f ^ x := rfl
  rw [h2] at h
  linear_combination h

end

end Desingularization.SemistableReduction.LevelIdeals
