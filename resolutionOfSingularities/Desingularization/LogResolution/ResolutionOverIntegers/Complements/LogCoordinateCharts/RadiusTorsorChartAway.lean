import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ComapBaseNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ResidueKernelLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁)

theorem radiusTorsorChart_le_away (hB : ChartAxioms Λ) [FaithfulSMul Λ K] [FaithfulSMul Λ K'] (hT : Transcendental K T) (hK' : IntermediateField.adjoin K {T} = ⊤)
    {C : Subalgebra Λ K} (hfr : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) (hNormal : IsNormal C)
    {A : Subalgebra Λ K} (hAC : A ≤ C) {m₁ m₂ : K} {r : ℕ} (hc1 : m₂ / m₁ ∈ C) (hc2 : (m₂ / m₁)⁻¹ ∈ C) :
    radiusTorsorChart A m₁ m₂ r T ≤ away (polynomialSubalgebra C T) T := by
  haveI : IsIntegrallyClosed C := NormalAffineChart.isIntegrallyClosed_of_isNormal (NormalAffineChart.isFractionRing_of_isFractionField hfr) hNormal
  have hT0 : T ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  have hEn := mem_away_of_isIntegral hB (T_mem_polynomialSubalgebra C T) hT0 (mem_polynomialSubalgebra_of_isIntegral C T hfr hT hK')
  have hTiE : T⁻¹ ∈ away (polynomialSubalgebra C T) T := Algebra.subset_adjoin (Or.inr rfl)
  have hPE : polynomialSubalgebra C T ≤ away (polynomialSubalgebra C T) T := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  let B0 : Subalgebra Λ K' := Algebra.adjoin Λ (((mapToExtensionField (K' := K') A : Subalgebra Λ K') : Set K') ∪
    {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹})
  have hB0E : B0 ≤ away (polynomialSubalgebra C T) T := by
    refine Algebra.adjoin_le (Set.union_subset ?_ (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · rintro _ ⟨a, ha, rfl⟩
      exact hPE (algebraMap_mem_polynomialSubalgebra C T ⟨a, hAC ha⟩)
    · exact mul_mem (hPE (algebraMap_mem_polynomialSubalgebra C T ⟨_, hc1⟩)) (hPE (pow_mem (T_mem_polynomialSubalgebra C T) r))
    · rw [mul_inv, ← map_inv₀, ← inv_pow]
      exact mul_mem (hPE (algebraMap_mem_polynomialSubalgebra C T ⟨_, hc2⟩)) (pow_mem hTiE r)
  show Algebra.adjoin Λ {x | IsIntegral B0 x} ≤ _
  exact Algebra.adjoin_le fun x hx => hEn x (isIntegral_of_le hB0E hx)

theorem exists_eq_evalAtT_div_pow_of_mem_away (hB : ChartAxioms Λ) [FaithfulSMul Λ K'] (C : Subalgebra Λ K) (hT0 : T ≠ 0) :
    ∀ y ∈ away (polynomialSubalgebra C T) T, ∃ n : ℕ, ∃ g : C[X], y = evalAtT C T g / T ^ n := fun y hy => by
  obtain ⟨n, g, hg⟩ := (hB.mem_away (T_mem_polynomialSubalgebra C T) hT0).1 hy
  refine ⟨n, g, ?_⟩
  rw [hg]
  field_simp

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ResidueKernelLocalization
