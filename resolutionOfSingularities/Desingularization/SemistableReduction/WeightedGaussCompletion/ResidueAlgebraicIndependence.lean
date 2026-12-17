import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.WeightedGaussCompletion.ResiduePolynomial
import Mathlib
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

theorem not_algebraicIndependent_of_isAlgebraic_adjoin {K : Type u} [Field K] (K1 : Subfield K) {i : ℕ} (τ : Fin i → K)
    (z : Fin (i + 1) → K) (halg : ∀ l, IsAlgebraic (Algebra.adjoin K1 (Set.range τ)) (z l)) :
    ¬ AlgebraicIndependent K1 z := by
  intro hz
  classical
  let Mt := AlgebraicIndependent.matroid K1 K
  have hI : Mt.Indep (Set.range z) := hz.to_subtype_range
  have hsub : Set.range z ⊆ Mt.closure (Set.range τ) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨l, rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).2 (halg l)
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := h1.trans (Mt.eRk_le_encard _)
  have h3 : (Set.range z).encard = ((i + 1 : ℕ) : ℕ∞) := by
    rw [← Set.image_univ, hz.injective.injOn.encard_image]; simp
  have h4 : (Set.range τ).encard ≤ ((i : ℕ) : ℕ∞) := by
    rw [← Set.image_univ]; exact (Set.encard_image_le _ _).trans (by simp)
  rw [h3] at h2
  have h5 := h2.trans h4
  norm_cast at h5
  omega

theorem norm_prod_le_one {K : Type u} [NormedField K] {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ j ∈ s, ‖f j‖ ≤ 1) : ‖∏ j ∈ s, f j‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h

theorem residue_prod_of_norm_le_one {K : Type u} [NormedField K] [IsUltrametricDist K] {ι : Type*} (s : Finset ι)
    (f : ι → K) (h : ∀ j ∈ s, ‖f j‖ ≤ 1) : residue (∏ j ∈ s, f j) = ∏ j ∈ s, residue (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      residue_mul (h a (Finset.mem_insert_self a s))
        (norm_prod_le_one s f fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem not_algebraicIndependent_residue_of_not_algebraicIndependent {K : Type u} [NormedField K] [IsUltrametricDist K] (K1 : Subfield K) {n : ℕ}
    (z : Fin n → K) (hz1 : ∀ l, ‖z l‖ ≤ 1) (hdep : ¬ AlgebraicIndependent K1 z) :
    ¬ AlgebraicIndependent (residueSubfield K1) (fun l => residue (z l)) := by
  classical
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨Q, hQ, hQ0⟩ := hdep
  have hne : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    intro h; exact hQ0 (MvPolynomial.support_eq_empty.1 h))
  obtain ⟨m0, hm0, hmax⟩ := Q.support.exists_max_image (fun m => ‖((Q.coeff m : K1) : K)‖) hne
  set t : K := ((Q.coeff m0 : K1) : K) with ht_def
  have ht0 : t ≠ 0 := by
    intro h
    exact (MvPolynomial.mem_support_iff.1 hm0) (Subtype.ext (by simpa [ht_def] using h))
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  let c : (Fin n →₀ ℕ) → K := fun m => t⁻¹ * ((Q.coeff m : K1) : K)
  have hc1 : ∀ m, ‖c m‖ ≤ 1 := by
    intro m
    by_cases hm : m ∈ Q.support
    · simp only [c, norm_mul, norm_inv]; exact (inv_mul_le_one₀ htn).2 (hmax m hm)
    · rw [MvPolynomial.notMem_support_iff] at hm; simp [c, hm]
  have hcK1 : ∀ m, c m ∈ K1 := fun m => K1.mul_mem (K1.inv_mem (Q.coeff m0).2) (Q.coeff m).2
  let cb : (Fin n →₀ ℕ) → residueSubfield K1 := fun m => ⟨residue (c m), residue_mem_residueSubfield (hcK1 m) (hc1 m)⟩
  let Qb : MvPolynomial (Fin n) (residueSubfield K1) := ∑ m ∈ Q.support, MvPolynomial.monomial m (cb m)
  have hP : ∀ m : Fin n →₀ ℕ, ‖∏ j ∈ m.support, z j ^ m j‖ ≤ 1 := fun m =>
    norm_prod_le_one _ _ fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz1 j)
  have hterm : ∀ m : Fin n →₀ ℕ,
      MvPolynomial.aeval (fun l => residue (z l)) (MvPolynomial.monomial m (cb m))
        = residue (c m * ∏ j ∈ m.support, z j ^ m j) := by
    intro m
    rw [MvPolynomial.aeval_monomial, residue_mul (hc1 m) (hP m),
      residue_prod_of_norm_le_one _ _ fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz1 j)]
    simp only [Finsupp.prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => (residue_pow (hz1 j) _).symm
  have hsum : ∑ m ∈ Q.support, c m * ∏ j ∈ m.support, z j ^ m j
      = t⁻¹ * MvPolynomial.aeval z Q := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [c, mul_assoc]; rfl
  rw [algebraicIndependent_iff]
  push Not
  refine ⟨Qb, ?_, ?_⟩
  · rw [map_sum, Finset.sum_congr rfl fun m _ => hterm m,
      ← residue_sum _ _ fun m _ => by rw [norm_mul]; exact mul_le_one₀ (hc1 m) (norm_nonneg _) (hP m),
      hsum, hQ, mul_zero, residue_zero]
  · intro h
    have h' := congrArg (MvPolynomial.coeff m0) h
    simp only [Qb, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero_apply,
      Finset.sum_ite_eq', hm0, if_true] at h'
    have h'' : residue (c m0) = 0 := congrArg Subtype.val h'
    simp only [c, ← ht_def, inv_mul_cancel₀ ht0, residue_one] at h''
    exact one_ne_zero h''

theorem not_algebraicIndependent_residue_of_isAlgebraic {K : Type u} [NormedField K] [IsUltrametricDist K] (K1 : Subfield K) {i : ℕ}
    (τ : Fin i → K) (z : Fin (i + 1) → K) (hz1 : ∀ l, ‖z l‖ ≤ 1)
    (halg : ∀ l, IsAlgebraic (K1 ⊔ Subfield.closure (Set.range τ) : Subfield K) (z l)) :
    ¬ AlgebraicIndependent (residueSubfield K1) (fun l => residue (z l)) := by
  classical
  apply not_algebraicIndependent_residue_of_not_algebraicIndependent K1 z hz1
  apply not_algebraicIndependent_of_isAlgebraic_adjoin K1 τ z
  intro l
  set F := IntermediateField.adjoin K1 (Set.range τ)
  have hle : (K1 ⊔ Subfield.closure (Set.range τ) : Subfield K) ≤ F.toSubfield := by
    refine sup_le ?_ ?_
    · intro x hx; exact IntermediateField.algebraMap_mem F (⟨x, hx⟩ : K1)
    · exact Subfield.closure_le.2 (IntermediateField.subset_adjoin K1 _)
  have hF : IsAlgebraic F (z l) := by
    obtain ⟨p, hp0, hp⟩ := halg l
    let f : (K1 ⊔ Subfield.closure (Set.range τ) : Subfield K) →+* F :=
      { toFun := fun e => ⟨e, hle e.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨p.map f, ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (f := f)
        (fun a b h => Subtype.ext (by have h' := congrArg (fun x : F => (x : K)) h; exact h'))).2 hp0
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp
  exact IntermediateField.isAlgebraic_adjoin_iff.1 hF

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
