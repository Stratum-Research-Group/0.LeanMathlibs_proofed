import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.IntegralEvaluation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_laurentSubalgebra_of_isIntegral (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') (hπ : (πB : K) ≠ 0)
    (hv : AlgebraicIndependent K v) (hgen : IntermediateField.adjoin K (Set.range v) = ⊤)
    (hA : ∀ x : K, IsIntegral A x → x ∈ A) (x : K') (hx : IsIntegral (laurentSubalgebra A πB v) x) : x ∈ laurentSubalgebra A πB v := by
  letI := (evalToLaurentSubalgebra A πB v).toAlgebra
  haveI := isLocalization_laurentSubalgebra A πB v hπ hv
  letI : Algebra (MvPolynomial (Fin l) A) K' := (evalToField A v).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin l) A) (laurentSubalgebra A πB v) K' :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨m, hm⟩, hmx⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (constMulProdX A πB l)) x hx
  obtain ⟨n, rfl⟩ := hm
  rw [Submonoid.smul_def, Algebra.smul_def] at hmx
  obtain ⟨f, hf⟩ := exists_evalToField_eq_of_isIntegral A v hv hgen hA _ hmx
  have hπ' : algebraMap K K' (πB : K) ≠ 0 := (map_ne_zero_iff _ (algebraMap K K').injective).mpr hπ
  have hd : evalToField A v (constMulProdX A πB l) ≠ 0 := by
    rw [evalToField_constMulProdX]
    exact mul_ne_zero hπ' (Finset.prod_ne_zero_iff.mpr fun i _ => hv.ne_zero i)
  have hf' : evalToField A v f = evalToField A v (constMulProdX A πB l) ^ n * x := by rw [hf, ← map_pow]; rfl
  have hx' : x = evalToField A v f * ((evalToField A v (constMulProdX A πB l))⁻¹) ^ n := by
    rw [hf', inv_pow]; field_simp
  rw [hx']
  refine mul_mem (evalToField_mem_laurentSubalgebra A πB v f) (pow_mem ?_ n)
  have := inv_constMulProdX_mem_laurentSubalgebra A πB v
  rwa [evalToField_constMulProdX, mul_inv, ← Finset.prod_inv_distrib]

theorem zpow_mem_of_mem_of_inv_mem {R : Subalgebra k K'} {x : K'} (h1 : x ∈ R) (h2 : x⁻¹ ∈ R) (z : ℤ) : x ^ z ∈ R := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem h1 n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem h2 _

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation
