import Mathlib

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

open MvPolynomial

theorem exists_etale_descent_of_injective {P B : Type u} [CommRing P] [CommRing B] (t : P →+* B) (ht : t.Etale) (F : Finset B) :
    ∃ (S : Set P) (Y : Set B), S.Finite ∧ Y.Finite ∧ Subring.closure (Set.range t ∪ Y) = ⊤ ∧
      ∀ (P₀ : Type u) [CommRing P₀] (i : P₀ →+* P), Function.Injective i → S ⊆ Set.range i →
      ∃ (B' : Type u) (_ : CommRing B') (t' : P₀ →+* B') (φ : B' →+* B), t'.Etale ∧ φ.comp t' = t.comp i ∧ Function.Injective φ ∧
        (∀ b ∈ F, b ∈ Set.range φ) ∧ (∀ y ∈ Y, y ∈ Set.range φ) ∧
        ∀ z, φ z ∈ Subring.closure (Set.range (t.comp i) ∪ Y) := by
  classical
  let := t.toAlgebra
  have hE : Algebra.Etale P B := ht
  rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero] at hE
  obtain ⟨ι, σ, _, _, Pr, hP⟩ := Algebra.IsStandardSmoothOfRelativeDimension.out (n := 0) (R := P) (S := B)
  choose q hq using Pr.aeval_val_surjective
  refine ⟨Pr.coeffs ∪ ⋃ b ∈ F, ((q b).coeffs : Set P), Set.range Pr.val, ?_, Set.finite_range _, ?_, ?_⟩
  · exact Pr.finite_coeffs.union (Set.Finite.biUnion F.finite_toSet fun b _ => Finset.finite_toSet _)
  · rw [eq_top_iff]
    intro b _
    rw [← hq b]
    induction q b using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure (Or.inr ⟨j, rfl⟩))
  · intro P₀ _ i hi hS
    let := i.toAlgebra
    let := (t.comp i).toAlgebra
    have : IsScalarTower P₀ P B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FaithfulSMul P₀ P := (faithfulSMul_iff_algebraMap_injective P₀ P).mpr hi
    have : Pr.HasCoeffs P₀ := ⟨fun x hx => hS (Or.inl hx)⟩
    let φ : Pr.ModelOfHasCoeffs P₀ →+* B :=
      ((Pr.tensorModelOfHasCoeffsHom P₀ : _ →+* B)).comp
        (Algebra.TensorProduct.includeRight : Pr.ModelOfHasCoeffs P₀ →ₐ[P₀] TensorProduct P₀ P (Pr.ModelOfHasCoeffs P₀)).toRingHom
    have hφ : ∀ y : MvPolynomial ι P₀, φ (Ideal.Quotient.mk _ y) = aeval Pr.val y := by
      intro y
      show Pr.tensorModelOfHasCoeffsHom P₀ (1 ⊗ₜ (Ideal.Quotient.mk _ y)) = _
      rw [Algebra.Presentation.tensorModelOfHasCoeffsHom_tmul]; simp
    have hEt : Algebra.Etale P₀ (Pr.ModelOfHasCoeffs P₀) := by
      rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero]
      exact ⟨_, _, _, inferInstance, Pr.ofHasCoeffs P₀, hP⟩
    refine ⟨Pr.ModelOfHasCoeffs P₀, inferInstance, algebraMap P₀ _, φ, RingHom.etale_algebraMap.mpr hEt, ?_, ?_, ?_, ?_, ?_⟩
    · ext a
      show φ (Ideal.Quotient.mk _ (C a)) = _
      rw [hφ, aeval_C]; rfl
    · have h1 : Function.Injective (Pr.tensorModelOfHasCoeffsHom P₀) := (Pr.tensorModelOfHasCoeffsEquiv P₀).injective
      have h2 : Function.Injective (Algebra.TensorProduct.includeRight :
          Pr.ModelOfHasCoeffs P₀ →ₐ[P₀] TensorProduct P₀ P (Pr.ModelOfHasCoeffs P₀)) :=
        Algebra.TensorProduct.includeRight_injective hi
      exact h1.comp h2
    · intro b hb
      have : q b ∈ Set.range (MvPolynomial.map (algebraMap P₀ P)) := by
        rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
        exact fun x hx => hS (Or.inr (Set.mem_biUnion hb hx))
      obtain ⟨r, hr⟩ := this
      refine ⟨Ideal.Quotient.mk _ r, ?_⟩
      rw [hφ, ← MvPolynomial.aeval_map_algebraMap P, hr, hq]
    · rintro _ ⟨j, rfl⟩
      exact ⟨Ideal.Quotient.mk _ (X j), by rw [hφ, aeval_X]⟩
    · intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [hφ]
      induction y using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure (Or.inr ⟨j, rfl⟩))

end Desingularization.SemistableReduction.LevelSubrings
