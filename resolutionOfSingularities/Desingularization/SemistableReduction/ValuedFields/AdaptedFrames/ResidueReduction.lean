import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeparableExtensionImage
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {m : ℕ} {κ K : Type u} [Field κ] [Field K] [Algebra κ K]

theorem exists_retraction : ∃ ρ : K →ₗ[κ] κ, ∀ c, ρ (algebraMap κ K c) = c := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap κ K)
    (LinearMap.ker_eq_bot.mpr (algebraMap κ K).injective)
  exact ⟨g, fun c => by simpa using LinearMap.congr_fun hg c⟩

noncomputable def polynomialResidueFun (ρ : K →ₗ[κ] κ) (q : Polynomial K) : Polynomial κ :=
  ∑ n ∈ q.support, Polynomial.monomial n (ρ (q.coeff n))

theorem coeff_polynomialReduceField (ρ : K →ₗ[κ] κ) (q : Polynomial K) (n : ℕ) :
    (polynomialResidueFun ρ q).coeff n = ρ (q.coeff n) := by
  simp only [polynomialResidueFun, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

noncomputable def polynomialResidue (ρ : K →ₗ[κ] κ) : Polynomial K →+ Polynomial κ where
  toFun := polynomialResidueFun ρ
  map_zero' := by apply Polynomial.ext; intro n; simp [coeff_polynomialReduceField]
  map_add' q r := by apply Polynomial.ext; intro n; simp [coeff_polynomialReduceField]

theorem coeff_polynomialReduce (ρ : K →ₗ[κ] κ) (q : Polynomial K) (n : ℕ) :
    (polynomialResidue ρ q).coeff n = ρ (q.coeff n) := coeff_polynomialReduceField ρ q n

noncomputable def mvPolynomialResidueFun (ρ : K →ₗ[κ] κ) (G : MvPolynomial (Fin m) (Polynomial K)) :
    MvPolynomial (Fin m) (Polynomial κ) :=
  ∑ α ∈ G.support, MvPolynomial.monomial α (polynomialResidue ρ (G.coeff α))

theorem coeff_mvPolynomialReduceField (ρ : K →ₗ[κ] κ) (G : MvPolynomial (Fin m) (Polynomial K)) (α) :
    (mvPolynomialResidueFun ρ G).coeff α = polynomialResidue ρ (G.coeff α) := by
  simp only [mvPolynomialResidueFun, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

noncomputable def mvPolynomialResidue (ρ : K →ₗ[κ] κ) :
    MvPolynomial (Fin m) (Polynomial K) →+ MvPolynomial (Fin m) (Polynomial κ) where
  toFun := mvPolynomialResidueFun ρ
  map_zero' := by apply MvPolynomial.ext; intro α; simp [coeff_mvPolynomialReduceField]
  map_add' q r := by apply MvPolynomial.ext; intro α; simp [coeff_mvPolynomialReduceField]

theorem coeff_mvPolynomialReduce (ρ : K →ₗ[κ] κ) (G : MvPolynomial (Fin m) (Polynomial K)) (α) :
    (mvPolynomialResidue ρ G).coeff α = polynomialResidue ρ (G.coeff α) := coeff_mvPolynomialReduceField ρ G α

theorem mvPolynomialReduce_smul (ρ : K →ₗ[κ] κ) (h : Polynomial K) (g : MvPolynomial (Fin m) κ) :
    mvPolynomialResidue ρ (h • map (Polynomial.C.comp (algebraMap κ K)) g) = polynomialResidue ρ h • map Polynomial.C g := by
  apply MvPolynomial.ext; intro α
  rw [coeff_mvPolynomialReduce, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_map, coeff_map]
  apply Polynomial.ext; intro n
  simp only [smul_eq_mul, RingHom.coe_comp, Function.comp_apply, coeff_polynomialReduce, Polynomial.coeff_mul_C]
  rw [mul_comm, ← Algebra.smul_def, ρ.map_smul, smul_eq_mul, mul_comm]

theorem mvPolynomialReduce_map (ρ : K →ₗ[κ] κ) (hρ : ∀ c, ρ (algebraMap κ K c) = c)
    (G : MvPolynomial (Fin m) (Polynomial κ)) :
    mvPolynomialResidue ρ (map (Polynomial.mapRingHom (algebraMap κ K)) G) = G := by
  apply MvPolynomial.ext; intro α
  rw [coeff_mvPolynomialReduce, coeff_map]
  apply Polynomial.ext; intro n
  simp [coeff_polynomialReduce, hρ]

theorem exists_descent (J : Set (MvPolynomial (Fin m) κ)) (G : MvPolynomial (Fin m) (Polynomial κ))
    (hG : map (Polynomial.mapRingHom (algebraMap κ K)) G ∈ extension (Polynomial.C.comp (algebraMap κ K)) J) :
    G ∈ extension Polynomial.C J := by
  obtain ⟨ρ, hρ⟩ := exists_retraction (κ := κ) (K := K)
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp hG
  rw [← mvPolynomialReduce_map ρ hρ G, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨j, hj, hji⟩ := (g i).2
  rw [← hji, mvPolynomialReduce_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction
