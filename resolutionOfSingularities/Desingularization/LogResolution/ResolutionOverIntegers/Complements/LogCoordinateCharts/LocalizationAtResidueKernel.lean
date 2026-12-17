import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorChartAway
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ResidueKernelLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁) (hT : Transcendental K T)

theorem le_localizationAtResidueKernel (hB : ChartAxioms Λ) [FaithfulSMul Λ K] [FaithfulSMul Λ K'] (hK' : IntermediateField.adjoin K {T} = ⊤)
    (hT₁ : Transcendental L T₁) (hρ : ∀ x, ρ x = 0 ↔ ¬ IsUnitIn η (x : K))
    (R' : Subalgebra Λ K') (hloc : IsLocalSubalgebra R') (hN : IsNormal R') {A : Subalgebra Λ K} {m₁ m₂ : K} {r : ℕ} (hr : 0 < r)
    (hAfr : IsFractionField A) (hsp : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T))
    (hu : IsUnitIn R' (algebraMap K K' (m₂ / m₁) * T ^ r))
    (h1 : IsUnitIn (comapBase (K := K) R') m₁) (h2 : IsUnitIn (comapBase (K := K) R') m₂) (hdown : comapBase (K := K) R' ≤ η) :
    R' ≤ localizationAtResidueKernel η T ρ T₁ hT := by
  obtain ⟨-, hBR, hfrR⟩ := hB.spec_iff.1 hsp
  set C := comapBase (K := K) R' with hCdef
  have hB0B : Algebra.adjoin Λ (((mapToExtensionField (K' := K') A : Subalgebra Λ K') : Set K') ∪
      {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹}) ≤ radiusTorsorChart A m₁ m₂ r T :=
    fun x hx => Algebra.subset_adjoin (show IsIntegral _ x from isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin Λ _)))
  have hAC : A ≤ C := fun a ha => hBR (hB0B (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hfr : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b := fun x => by
    obtain ⟨a, ha, b, hb, h0, rfl⟩ := hAfr x
    exact ⟨a, hAC ha, b, hAC hb, h0, rfl⟩
  have hc1 : m₂ / m₁ ∈ C := by rw [div_eq_mul_inv]; exact mul_mem h2.1 h1.2.2
  have hc2 : (m₂ / m₁)⁻¹ ∈ C := by rw [inv_div, div_eq_mul_inv]; exact mul_mem h1.1 h2.2.2
  have hcU : IsUnitIn C (m₂ / m₁) := ⟨hc1, div_ne_zero h2.2.1 h1.2.1, hc2⟩
  have hTUnit := isUnitIn_of_isUnitIn_algebraMap_mul_pow T hN hr hcU hu
  have hT0 : T ≠ 0 := hTUnit.2.1
  have hBE := radiusTorsorChart_le_away T hB hT hK' hfr (isNormal_comapBase hN) hAC (r := r) hc1 hc2
  intro x hx
  obtain ⟨b₁, hb₁, b₂, hb₂, hu₂, rfl⟩ := hfrR x hx
  obtain ⟨n, a, rfl⟩ := exists_eq_evalAtT_div_pow_of_mem_away T hB C hT0 b₁ (hBE hb₁)
  obtain ⟨m, c, rfl⟩ := exists_eq_evalAtT_div_pow_of_mem_away T hB C hT0 b₂ (hBE hb₂)
  have hc0 : evalAtT C T c ≠ 0 := (div_ne_zero_iff.1 hu₂.2.1).1
  let ι := (Subalgebra.inclusion hdown).toRingHom
  have hPc : residueEvalAtT η ρ T₁ (c.map ι) ≠ 0 := by
    intro h0
    have hall := (residueEvalAtT_eq_zero_iff η ρ T₁ hT₁ _).1 h0
    have hnon : ∀ i, algebraMap K K' (c.coeff i : K) ∈ nonUnitsIn R' := by
      intro i
      refine ⟨(c.coeff i).2, fun hU => ?_⟩
      have hη := (hρ _).1 (hall i)
      rw [coeff_map] at hη
      exact hη ⟨hdown (c.coeff i).2, fun h => hU.2.1 (by rw [show ((c.coeff i : C) : K) = 0 from h, map_zero]),
        hdown (show (c.coeff i : K)⁻¹ ∈ C from by
          show algebraMap K K' (c.coeff i : K)⁻¹ ∈ R'; rw [map_inv₀]; exact hU.2.2)⟩
    have hn := evalAtT_mem_nonUnitsIn hB hloc hTUnit.1 c hnon
    have : evalAtT C T c = (evalAtT C T c / T ^ m) * T ^ m := by field_simp
    rw [this] at hn
    exact hn.2 (isUnitIn_mul hu₂ (isUnitIn_pow hTUnit m))
  have hPc' : residueEvalAtT η ρ T₁ (c.map ι * X ^ n) ≠ 0 := by
    rw [map_mul, map_pow, residueEvalAtT_X]
    exact mul_ne_zero hPc (pow_ne_zero _ (ne_zero_of_transcendental T₁ hT₁))
  refine (mem_localizationAtResidueKernel η T ρ T₁ hT).2 ⟨a.map ι * X ^ m, c.map ι * X ^ n, hPc', ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, evalAtT_X, evalAtT_map_inclusion, evalAtT_map_inclusion]
  field_simp

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ResidueKernelLocalization
