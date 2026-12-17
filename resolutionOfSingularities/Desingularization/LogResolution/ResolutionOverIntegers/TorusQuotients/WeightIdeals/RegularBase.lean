import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PolynomialEvaluationToField
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogRegularityOfRegularLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']

theorem isRegularLocalRing_comapBase {E R : Subalgebra k K''} {T : K''} (hR : R ∈ spec E) (hinv : IsWeightInvariant (K' := K') T E)
    (hT : IsUnitIn R T) (htr : Transcendental K' T) [IsLocalRing (comapBase (K := K') R)]
    [IsNoetherianRing (comapBase (K := K') R)] (hreg : IsRegularLocalRing R) :
    IsRegularLocalRing (comapBase (K := K') R) := by
  let _ : IsLocalRing R := hreg.toIsLocalRing
  have hER : E ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR
  let φ := polyEvalToSubalgebra (K' := K') R T hT.1
  let _ : Algebra (MvPolynomial (Fin 1) (comapBase (K := K') R)) R := φ.toAlgebra
  let P := (IsLocalRing.maximalIdeal R).comap φ
  have hPmem : ∀ y, y ∈ P ↔ ¬ IsUnitIn R ((φ y : R) : K'') := by
    intro y
    show φ y ∈ IsLocalRing.maximalIdeal R ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnitIn_iff_isUnit_mk (φ y).2]
  have hloc : IsLocalization P.primeCompl R := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hy' : IsUnitIn R ((φ y : R) : K'') := by
        by_contra h; exact hy ((hPmem y).2 h)
      rw [RingHom.algebraMap_toAlgebra]
      exact (isUnitIn_iff_isUnit_mk (φ y).2).1 hy'
    · intro z
      obtain ⟨-, -, hlocof⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hR
      obtain ⟨a, ha, b, hb, hbU, hz⟩ := hlocof z z.2
      obtain ⟨qa, na, hqa⟩ := exists_polyEvalToField_eq_mul_pow (K' := K') hinv hER hT a ha
      obtain ⟨qb, nb, hqb⟩ := exists_polyEvalToField_eq_mul_pow (K' := K') hinv hER hT b hb
      have hval : ((φ (qb * MvPolynomial.X 0 ^ na) : R) : K'') = b * T ^ nb * T ^ na := by
        rw [coe_polyEvalToSubalgebra, map_mul, map_pow, hqb, polyEvalToField_X]
      have hmem : qb * MvPolynomial.X 0 ^ na ∈ P.primeCompl := by
        intro hP
        refine (hPmem _).1 hP ?_
        rw [hval]
        exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul hbU (isUnitIn_pow hT nb)) (isUnitIn_pow hT na)
      refine ⟨(qa * MvPolynomial.X 0 ^ nb, ⟨_, hmem⟩), ?_⟩
      apply Subtype.ext
      rw [RingHom.algebraMap_toAlgebra, Subalgebra.coe_mul]
      change (z : K'') * ((φ (qb * MvPolynomial.X 0 ^ na) : R) : K'') = ((φ (qa * MvPolynomial.X 0 ^ nb) : R) : K'')
      rw [hval, coe_polyEvalToSubalgebra, map_mul, map_pow, hqa, polyEvalToField_X, hz]
      have hb0 : b ≠ 0 := hbU.2.1
      field_simp
    · intro x y hxy
      refine ⟨1, ?_⟩
      have hxy' : ((φ x : R) : K'') = ((φ y : R) : K'') := by
        rw [RingHom.algebraMap_toAlgebra] at hxy; rw [hxy]
      rw [coe_polyEvalToSubalgebra, coe_polyEvalToSubalgebra] at hxy'
      rw [polyEvalToField_injective R htr hxy']
  have e : R ≃+* Localization.AtPrime P :=
    (IsLocalization.algEquiv P.primeCompl R (Localization.AtPrime P)).toRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime P) := IsRegularLocalRing.of_ringEquiv e
  have hP : P.comap MvPolynomial.C = IsLocalRing.maximalIdeal (comapBase (K := K') R) := by
    ext c
    rw [Ideal.mem_comap, hPmem, coe_polyEvalToSubalgebra, polyEvalToField_C, isUnitIn_algebraMap_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnitIn_iff_isUnit_mk c.2]
  exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.polynomialLocalizationIsRegularIff (comapBase (K := K') R) 1 P hP).2 this

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogRegularityOfRegularLocalRing
