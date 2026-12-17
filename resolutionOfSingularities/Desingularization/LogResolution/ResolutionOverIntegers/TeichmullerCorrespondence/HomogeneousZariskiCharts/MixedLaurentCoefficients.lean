import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductTiltInvertibleIdealRoot
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace PrimesInMixedLaurentExtension

variable {Λ K₂ K₃ : Type u} [CommRing Λ] [Field K₂] [Field K₃] [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K₂ K₃]
  [IsScalarTower Λ K₂ K₃]

def mixedLaurentExtension (D : Subalgebra Λ K₂) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K₃) : Subalgebra Λ K₃ :=
  Algebra.adjoin Λ ((mapToExtensionField (K' := K₃) D : Set K₃) ∪ Set.range z ∪ {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹})

noncomputable def evalCoeffsSubalgebra (D : Subalgebra Λ K₂) {ι : Type*} (z : ι → K₃) : MvPolynomial ι D →+* K₃ :=
  (MvPolynomial.aeval z : MvPolynomial ι K₂ →ₐ[K₂] K₃).toRingHom.comp (MvPolynomial.map (algebraMap D K₂))

theorem evalCoeffsSubalgebra_C (D : Subalgebra Λ K₂) {ι : Type*} (z : ι → K₃) (d : D) :
    evalCoeffsSubalgebra D z (MvPolynomial.C d) = algebraMap K₂ K₃ d := by
  simp [evalCoeffsSubalgebra]

theorem evalCoeffsSubalgebra_X (D : Subalgebra Λ K₂) {ι : Type*} (z : ι → K₃) (i : ι) : evalCoeffsSubalgebra D z (MvPolynomial.X i) = z i := by
  simp [evalCoeffsSubalgebra]

theorem evalCoeffsSubalgebra_injective (D : Subalgebra Λ K₂) {ι : Type*} {z : ι → K₃} (hz : AlgebraicIndependent K₂ z) :
    Function.Injective (evalCoeffsSubalgebra D z) :=
  (algebraicIndependent_iff_injective_aeval.1 hz).comp (MvPolynomial.map_injective _ Subtype.val_injective)

noncomputable def invertedVarsMonomial (D : Subalgebra Λ K₂) (e₁ e₂ : ℕ) : MvPolynomial (Fin (e₁ + e₂)) D :=
  ∏ i : Fin e₁, MvPolynomial.X (Fin.castAdd e₂ i)

theorem algebraMap_mem_mapToExtensionField {D : Subalgebra Λ K₂} (d : D) : algebraMap K₂ K₃ d ∈ (mapToExtensionField (K' := K₃) D : Set K₃) :=
  ⟨d, d.2, rfl⟩

theorem evalCoeffsSubalgebra_mem_mixedLaurentExtension (D : Subalgebra Λ K₂) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K₃) (P : MvPolynomial (Fin (e₁ + e₂)) D) :
    evalCoeffsSubalgebra D z P ∈ mixedLaurentExtension D e₁ e₂ z := by
  induction P using MvPolynomial.induction_on with
  | C d => rw [evalCoeffsSubalgebra_C]; exact Algebra.subset_adjoin (Or.inl (Or.inl (algebraMap_mem_mapToExtensionField d)))
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, evalCoeffsSubalgebra_X]; exact mul_mem hP (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem evalCoeffsSubalgebra_invertedVarsMonomial (D : Subalgebra Λ K₂) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K₃) :
    evalCoeffsSubalgebra D z (invertedVarsMonomial D e₁ e₂) = ∏ i : Fin e₁, z (Fin.castAdd e₂ i) := by
  simp [invertedVarsMonomial, map_prod, evalCoeffsSubalgebra_X]

theorem inv_prod_mem_mixedLaurentExtension (D : Subalgebra Λ K₂) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K₃) :
    (∏ i : Fin e₁, z (Fin.castAdd e₂ i))⁻¹ ∈ mixedLaurentExtension D e₁ e₂ z := by
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem exists_mul_pow_eq_evalCoeffsSubalgebra (D : Subalgebra Λ K₂) {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → K₃} (hz : AlgebraicIndependent K₂ z)
    {c : K₃} (hc : c ∈ mixedLaurentExtension D e₁ e₂ z) :
    ∃ (P : MvPolynomial (Fin (e₁ + e₂)) D) (n : ℕ), c * (∏ i : Fin e₁, z (Fin.castAdd e₂ i)) ^ n = evalCoeffsSubalgebra D z P := by
  set u := ∏ i : Fin e₁, z (Fin.castAdd e₂ i) with hu
  have hzi : ∀ i, z i ≠ 0 := fun i => hz.ne_zero i
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨d, hd, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C ⟨d, hd⟩, 0, by rw [evalCoeffsSubalgebra_C]; simp⟩
    · exact ⟨MvPolynomial.X i, 0, by rw [evalCoeffsSubalgebra_X]; simp⟩
    · refine ⟨∏ k ∈ Finset.univ.erase i, MvPolynomial.X (Fin.castAdd e₂ k), 1, ?_⟩
      rw [map_prod, pow_one, hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc,
        inv_mul_cancel₀ (hzi _), one_mul]
      simp [evalCoeffsSubalgebra_X]
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap Λ D r), 0, ?_⟩
    rw [evalCoeffsSubalgebra_C, pow_zero, mul_one]
    simp [← IsScalarTower.algebraMap_apply]
  | add x y _ _ a b =>
    obtain ⟨P, n, hP⟩ := a
    obtain ⟨Q, m, hQ⟩ := b
    refine ⟨P * invertedVarsMonomial D e₁ e₂ ^ m + Q * invertedVarsMonomial D e₁ e₂ ^ n, n + m, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, evalCoeffsSubalgebra_invertedVarsMonomial, ← hu, ← hP, ← hQ]
    ring
  | mul x y _ _ a b =>
    obtain ⟨P, n, hP⟩ := a
    obtain ⟨Q, m, hQ⟩ := b
    refine ⟨P * Q, n + m, ?_⟩
    rw [map_mul, ← hP, ← hQ]
    ring

end PrimesInMixedLaurentExtension
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
