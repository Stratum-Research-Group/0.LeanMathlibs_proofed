import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PolydiscInvariance.WeightLattice
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.WeightLattice
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j)

lemma algebraicIndependent_basisHomogeneousElement (L : IntermediateField k K) (hL : ∀ x ∈ L, x ∈ G.pc 0) : AlgebraicIndependent L (basisHomogeneousElement G) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  let w : (Fin (weightLatticeRank G) →₀ ℕ) → Fin j → ℤ := fun d => weightOfExponent G (fun a => (d a : ℤ))
  have hw : Function.Injective w := by
    intro d e h
    have := eq_of_weightOfExponent_eq G h
    ext a; exact_mod_cast congrFun this a
  let term : (Fin (weightLatticeRank G) →₀ ℕ) → K := fun d => ((MvPolynomial.coeff d p : L) : K) * ∏ a, basisHomogeneousElement G a ^ d a
  have hterm : ∀ d, term d ∈ G.pc (w d) := by
    intro d
    have h1 := hL _ (p.coeff d).2
    have h2 : ∏ a, basisHomogeneousElement G a ^ d a = basisMonomial G (fun a => (d a : ℤ)) := by simp [basisMonomial, zpow_natCast]
    have := G.mul _ _ _ _ h1 (h2 ▸ basisMonomial_mem_component G (fun a => (d a : ℤ)))
    simpa [term] using this
  have hsum : ∑ d ∈ p.support, term d = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
    simpa [term] using hp
  have hsum' : ∑ l ∈ p.support.image w, term (Function.invFun w l) = 0 := by
    rw [Finset.sum_image (fun x _ y _ h => hw h)]
    simpa [Function.leftInverse_invFun hw _] using hsum
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero G.pc).1 G.indep (p.support.image w)
    (fun l => term (Function.invFun w l)) (by
      intro l hl
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hl
      rw [Function.leftInverse_invFun hw d]; exact hterm d) hsum'
  refine MvPolynomial.ext _ _ (fun d => ?_)
  by_contra hd
  rw [MvPolynomial.coeff_zero_apply] at hd
  have hmem : d ∈ p.support := MvPolynomial.mem_support_iff.2 hd
  have := hz (w d) (Finset.mem_image_of_mem w hmem)
  rw [Function.leftInverse_invFun hw d] at this
  simp only [term, mul_eq_zero] at this
  rcases this with h | h
  · exact hd (by simpa using h)
  · exact (Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (basisHomogeneousElement_ne_zero G a)) h

lemma adjoin_degreeZero_union_basis_eq_top : IntermediateField.adjoin k (Set.range (IntermediateField.adjoin k (G.pc 0 : Set K)).val ∪
    Set.range (basisHomogeneousElement G)) = ⊤ := by
  set M := IntermediateField.adjoin k (Set.range (IntermediateField.adjoin k (G.pc 0 : Set K)).val ∪
    Set.range (basisHomogeneousElement G)) with hM
  have h0 : ∀ f ∈ G.pc 0, f ∈ M := by
    intro f hf
    refine IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨f, IntermediateField.subset_adjoin _ _ hf⟩, rfl⟩)
  have hmono : ∀ n, basisMonomial G n ∈ M := by
    intro n
    refine IntermediateField.prod_mem _ fun a _ => ?_
    have hc : basisHomogeneousElement G a ∈ M := IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)
    exact M.pow_mem hc (n a)
  have hhom : ∀ l, ∀ f ∈ G.pc l, f ∈ M := by
    intro l f hf
    by_cases hf0 : f = 0
    · rw [hf0]; exact M.zero_mem
    obtain ⟨n, -, hn⟩ := exists_mul_inv_basisMonomial_mem_component_zero G hf hf0
    have : f = f * (basisMonomial G n)⁻¹ * basisMonomial G n := by field_simp [basisMonomial_ne_zero G n]
    rw [this]; exact M.mul_mem (h0 _ hn) (hmono n)
  have hsup : ∀ f ∈ ⨆ l, G.pc l, f ∈ M := by
    intro f hf
    have hle : (⨆ l, G.pc l) ≤ Subalgebra.toSubmodule M.toSubalgebra :=
      iSup_le fun l f hf => hhom l f hf
    exact hle hf
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  exact M.div_mem (hsup a ha) (hsup b hb)

lemma isPureTranscendentalExtension_basisHomogeneousElement : IsPureTranscendentalExtension (IntermediateField.adjoin k (G.pc 0 : Set K)).val (basisHomogeneousElement G) := by
  refine ⟨algebraicIndependent_basisHomogeneousElement G _ ?_, adjoin_degreeZero_union_basis_eq_top G⟩
  rintro x ⟨y, rfl⟩
  exact mem_component_zero_of_mem_adjoin G y y.2
end

end Desingularization.SemistableReduction.CubeTranslations.WeightLattice
