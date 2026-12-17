import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemNormEstimates
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem existsBoundedSolution_of_isLargeHahnField [IsAlgClosed Ω] [Fact p.Prime] (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Y : PushedValuation X) :
    ExistsBoundedSolution Y := by
  intro t
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set R : ℝ := ((Y.ru⁻¹ : ℝ≥0) : ℝ) with hRdef
  let α : Fin X.e → Fin X.e → ℕ → Ω := fun l j i => (X.ψ t l (Sum.inl j)).coeff i
  let β : Fin X.e → Ω := fun l =>
    ∑ j, ∑ i ∈ Finset.range (X.D + 1), (X.ψ t l (Sum.inr j)).coeff i * normalizedParameter Y j ^ p ^ i
  have hα : ∀ l j i, ‖α l j i‖ ≤ 1 := fun l j i => SolutionNorms.norm_le_one_of_mem_centerSubalgebraAdjoin hB hga X _ (X.ψ_mem t l _ i).1
  have hA : ‖(Matrix.of fun l j => α l j X.D).det‖ = 1 := (X.ψ_lead t).2
  have hβ : ∀ l, ‖β l‖ ≤ R ^ p ^ X.D := fun l =>
    SolutionNorms.norm_sum_mul_pow_pow_le (by omega) _ _ R (SolutionNorms.one_le_gaussRadius_inv Y) (fun j i => SolutionNorms.norm_le_one_of_mem_centerSubalgebraAdjoin hB hga X _ (X.ψ_mem t l _ i).1)
      (fun j => (SolutionNorms.norm_normalizedParameter Y j).le)
  obtain ⟨s, hs, hsR⟩ := Desingularization.HenselianFunctions.PowerSubstitution.NormBounds.PowerSumSolutions.exists_sum_mul_pow_pow_add_eq_zero_norm_le hp α β R (SolutionNorms.one_le_gaussRadius_inv Y) hα hA hβ
  refine ⟨s, fun l => ?_, fun i => SolutionNorms.nnnorm_le_of_norm_le Y (hsR i)⟩
  have e1 : ∀ j, ((X.ψ t l (Sum.inl j)).sum fun i z => id z * s j ^ p ^ i) =
      ∑ i ∈ Finset.range (X.D + 1), α l j i * s j ^ p ^ i := fun j =>
    SolutionNorms.polynomial_sum_eq_sum_range p X.D id rfl _ (X.ψ_deg t l _) _
  have e2 : ∀ j, ((X.ψ t l (Sum.inr j)).sum fun i z => id z * normalizedParameter Y j ^ p ^ i) =
      ∑ i ∈ Finset.range (X.D + 1), (X.ψ t l (Sum.inr j)).coeff i * normalizedParameter Y j ^ p ^ i := fun j =>
    SolutionNorms.polynomial_sum_eq_sum_range p X.D id rfl _ (X.ψ_deg t l _) _
  rw [SolutionNorms.additiveSystemValue_eq_sum, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_congr rfl fun j _ => e2 j]
  exact hs l

theorem existsBoundedInverseSolution_of_isLargeHahnField [IsAlgClosed Ω] [Fact p.Prime] (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Y : PushedValuation X) :
    ExistsBoundedInverseSolution Y := by
  intro t
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set R : ℝ := ((Y.ru⁻¹ : ℝ≥0) : ℝ) with hRdef
  let α : Fin X.e → Fin X.e → ℕ → Ω := fun l j i => (FF t).g.symm ((X.ψ t l (Sum.inr j)).coeff i)
  let β : Fin X.e → Ω := fun l =>
    ∑ j, ∑ i ∈ Finset.range (X.D + 1), (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff i) * normalizedParameter Y j ^ p ^ i
  have hα : ∀ l j i, ‖α l j i‖ ≤ 1 := fun l j i => SolutionNorms.norm_le_one_of_mem_localHenselization hB hga X _ (X.ψ_mem t l _ i).2
  have hM : (Matrix.of fun l j => α l j X.D) = 1 := by
    ext l j
    simp only [Matrix.of_apply, α, (X.ψ_lead t).1 l j, Matrix.one_apply]
    split_ifs <;> simp
  have hA : ‖(Matrix.of fun l j => α l j X.D).det‖ = 1 := by rw [hM, Matrix.det_one, norm_one]
  have hβ : ∀ l, ‖β l‖ ≤ R ^ p ^ X.D := fun l =>
    SolutionNorms.norm_sum_mul_pow_pow_le (by omega) _ _ R (SolutionNorms.one_le_gaussRadius_inv Y) (fun j i => SolutionNorms.norm_le_one_of_mem_localHenselization hB hga X _ (X.ψ_mem t l _ i).2)
      (fun j => (SolutionNorms.norm_normalizedParameter Y j).le)
  obtain ⟨σ, hs, hsR⟩ := Desingularization.HenselianFunctions.PowerSubstitution.NormBounds.PowerSumSolutions.exists_sum_mul_pow_pow_add_eq_zero_norm_le hp α β R (SolutionNorms.one_le_gaussRadius_inv Y) hα hA hβ
  refine ⟨σ, fun l => ?_, fun i => SolutionNorms.nnnorm_le_of_norm_le Y (hsR i)⟩
  have e1 : ∀ j, ((X.ψ t l (Sum.inl j)).sum fun i z => (FF t).g.symm z * normalizedParameter Y j ^ p ^ i) =
      ∑ i ∈ Finset.range (X.D + 1), (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff i) * normalizedParameter Y j ^ p ^ i := fun j =>
    SolutionNorms.polynomial_sum_eq_sum_range p X.D (fun z => (FF t).g.symm z) (map_zero _) _ (X.ψ_deg t l _) _
  have e2 : ∀ j, ((X.ψ t l (Sum.inr j)).sum fun i z => (FF t).g.symm z * σ j ^ p ^ i) =
      ∑ i ∈ Finset.range (X.D + 1), α l j i * σ j ^ p ^ i := fun j =>
    SolutionNorms.polynomial_sum_eq_sum_range p X.D (fun z => (FF t).g.symm z) (map_zero _) _ (X.ψ_deg t l _) _
  rw [SolutionNorms.additiveSystemValue_eq_sum, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_congr rfl fun j _ => e2 j, add_comm]
  exact hs l

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
