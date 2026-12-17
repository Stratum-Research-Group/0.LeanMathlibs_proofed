import Desingularization.SemistableReduction.LevelSubgroups.LinearSubstitution

open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

variable {m : ℕ} {κ K : Type u} [Field κ] [Field K] [Algebra κ K]

theorem exists_retraction_algebraMap : ∃ ρ : K →ₗ[κ] κ, ∀ c, ρ (algebraMap κ K c) = c := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap κ K)
    (LinearMap.ker_eq_bot.mpr (algebraMap κ K).injective)
  exact ⟨g, fun c => by simpa using LinearMap.congr_fun hg c⟩

noncomputable def mapCoeffsLinearMap (ρ : K →ₗ[κ] κ) (q : Polynomial K) : Polynomial κ :=
  ∑ n ∈ q.support, Polynomial.monomial n (ρ (q.coeff n))

theorem coeff_mapCoeffsLinearMap (ρ : K →ₗ[κ] κ) (q : Polynomial K) (n : ℕ) :
    (mapCoeffsLinearMap ρ q).coeff n = ρ (q.coeff n) := by
  simp only [mapCoeffsLinearMap, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

noncomputable def polynomialRetraction (ρ : K →ₗ[κ] κ) : Polynomial K →+ Polynomial κ where
  toFun := mapCoeffsLinearMap ρ
  map_zero' := by apply Polynomial.ext; intro n; simp [coeff_mapCoeffsLinearMap]
  map_add' q r := by apply Polynomial.ext; intro n; simp [coeff_mapCoeffsLinearMap]

theorem coeff_polynomialRetraction (ρ : K →ₗ[κ] κ) (q : Polynomial K) (n : ℕ) :
    (polynomialRetraction ρ q).coeff n = ρ (q.coeff n) := coeff_mapCoeffsLinearMap ρ q n

noncomputable def mvPolynomialRetractionFun (ρ : K →ₗ[κ] κ) (G : MvPolynomial (Fin m) (Polynomial K)) :
    MvPolynomial (Fin m) (Polynomial κ) :=
  ∑ α ∈ G.support, monomial α (polynomialRetraction ρ (G.coeff α))

theorem coeff_mvPolynomialRetractionFun (ρ : K →ₗ[κ] κ) (G : MvPolynomial (Fin m) (Polynomial K)) (α) :
    (mvPolynomialRetractionFun ρ G).coeff α = polynomialRetraction ρ (G.coeff α) := by
  simp only [mvPolynomialRetractionFun, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

noncomputable def mvPolynomialRetraction (ρ : K →ₗ[κ] κ) :
    MvPolynomial (Fin m) (Polynomial K) →+ MvPolynomial (Fin m) (Polynomial κ) where
  toFun := mvPolynomialRetractionFun ρ
  map_zero' := by apply MvPolynomial.ext; intro α; simp [coeff_mvPolynomialRetractionFun]
  map_add' q r := by apply MvPolynomial.ext; intro α; simp [coeff_mvPolynomialRetractionFun]

theorem coeff_mvPolynomialRetraction (ρ : K →ₗ[κ] κ) (G : MvPolynomial (Fin m) (Polynomial K)) (α) :
    (mvPolynomialRetraction ρ G).coeff α = polynomialRetraction ρ (G.coeff α) := coeff_mvPolynomialRetractionFun ρ G α

theorem mvPolynomialRetraction_smul_map (ρ : K →ₗ[κ] κ) (h : Polynomial K) (g : MvPolynomial (Fin m) κ) :
    mvPolynomialRetraction ρ (h • map (Polynomial.C.comp (algebraMap κ K)) g) = polynomialRetraction ρ h • map Polynomial.C g := by
  apply MvPolynomial.ext; intro α
  rw [coeff_mvPolynomialRetraction, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_map, coeff_map]
  apply Polynomial.ext; intro n
  simp only [smul_eq_mul, RingHom.coe_comp, Function.comp_apply, coeff_polynomialRetraction, Polynomial.coeff_mul_C]
  rw [mul_comm, ← Algebra.smul_def, ρ.map_smul, smul_eq_mul, mul_comm]

theorem mvPolynomialRetraction_map_algebraMap (ρ : K →ₗ[κ] κ) (hρ : ∀ c, ρ (algebraMap κ K c) = c)
    (G : MvPolynomial (Fin m) (Polynomial κ)) :
    mvPolynomialRetraction ρ (map (Polynomial.mapRingHom (algebraMap κ K)) G) = G := by
  apply MvPolynomial.ext; intro α
  rw [coeff_mvPolynomialRetraction, coeff_map]
  apply Polynomial.ext; intro n
  simp [coeff_polynomialRetraction, hρ]

theorem mem_spanMap_C_of_map_algebraMap_mem (J : Set (MvPolynomial (Fin m) κ)) (G : MvPolynomial (Fin m) (Polynomial κ))
    (hG : map (Polynomial.mapRingHom (algebraMap κ K)) G ∈ spanMap (Polynomial.C.comp (algebraMap κ K)) J) :
    G ∈ spanMap Polynomial.C J := by
  obtain ⟨ρ, hρ⟩ := exists_retraction_algebraMap (κ := κ) (K := K)
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp hG
  rw [← mvPolynomialRetraction_map_algebraMap ρ hρ G, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨j, hj, hji⟩ := (g i).2
  rw [← hji, mvPolynomialRetraction_smul_map]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

end Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction
