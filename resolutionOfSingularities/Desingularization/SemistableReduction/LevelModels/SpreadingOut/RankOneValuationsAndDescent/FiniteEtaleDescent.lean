import Mathlib
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift

open MvPolynomial

theorem exists_finite_etale_descent {P B : Type u} [CommRing P] [CommRing B] (t : P →+* B) (ht : t.Etale) :
    ∃ (S : Set P) (Y : Set B), S.Finite ∧ Y.Finite ∧ Subring.closure (Set.range t ∪ Y) = ⊤ ∧
      ∀ (P₀ : Type u) [CommRing P₀] (i : P₀ →+* P), Function.Injective i → S ⊆ Set.range i →
      ∃ (B' : Type u) (_ : CommRing B') (t' : P₀ →+* B') (φ : B' →+* B), t'.Etale ∧ φ.comp t' = t.comp i ∧
        Function.Injective φ ∧ ∀ b, b ∈ Set.range φ ↔ b ∈ Subring.closure (Set.range (t.comp i) ∪ Y) := by
  classical
  let := t.toAlgebra
  have hE : Algebra.Etale P B := ht
  rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero] at hE
  obtain ⟨ι, σ, _, _, Pr, hP⟩ := Algebra.IsStandardSmoothOfRelativeDimension.out (n := 0) (R := P) (S := B)
  choose q hq using Pr.aeval_val_surjective
  refine ⟨Pr.coeffs, Set.range Pr.val, Pr.finite_coeffs, Set.finite_range _, ?_, ?_⟩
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
    have : Pr.HasCoeffs P₀ := ⟨fun x hx => hS hx⟩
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
    have hφt : φ.comp (algebraMap P₀ (Pr.ModelOfHasCoeffs P₀)) = t.comp i := by
      ext a
      show φ (Ideal.Quotient.mk _ (C a)) = _
      rw [hφ, aeval_C]; rfl
    refine ⟨Pr.ModelOfHasCoeffs P₀, inferInstance, algebraMap P₀ _, φ, RingHom.etale_algebraMap.mpr hEt, hφt, ?_, ?_⟩
    · have h1 : Function.Injective (Algebra.TensorProduct.includeRight :
          Pr.ModelOfHasCoeffs P₀ →ₐ[P₀] TensorProduct P₀ P (Pr.ModelOfHasCoeffs P₀)) :=
        Algebra.TensorProduct.includeRight_injective hi
      have h2 : Function.Injective (Pr.tensorModelOfHasCoeffsHom P₀) := (Pr.tensorModelOfHasCoeffsEquiv P₀).injective
      exact h2.comp h1
    · intro b
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [hφ]
        induction y using MvPolynomial.induction_on with
        | C a => rw [aeval_C]; exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure (Or.inr ⟨j, rfl⟩))
      · intro hb
        have hle : Subring.closure (Set.range (t.comp i) ∪ Set.range Pr.val) ≤ φ.range := by
          rw [Subring.closure_le]
          rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨algebraMap P₀ _ a, RingHom.congr_fun hφt a⟩
          · exact ⟨Ideal.Quotient.mk _ (X j), by rw [hφ, aeval_X]⟩
        exact hle hb

end Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift
