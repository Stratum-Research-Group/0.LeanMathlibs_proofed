import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleOfDifferentials
open KaehlerDifferential TensorProduct

universe u

section

variable {Q : Type*} [CommRing Q] {σ : Type*} [Fintype σ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyEtale_of_span_differentials_basis {L : Type*} [CommRing L] [Algebra Q L] [Algebra (MvPolynomial σ Q) L]
    [IsScalarTower Q (MvPolynomial σ Q) L] [Algebra.FormallySmooth Q L]
    (b : Module.Basis σ L Ω[L⁄Q])
    (hspan : Submodule.span L (Set.range fun i =>
      D Q L (algebraMap (MvPolynomial σ Q) L (MvPolynomial.X i))) = ⊤) :
    Algebra.FormallyEtale (MvPolynomial σ Q) L := by
  set P := MvPolynomial σ Q
  let F := mapBaseChange Q P L
  have hsurj : Function.Surjective F := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(1 : L) ⊗ₜ D Q P (MvPolynomial.X i), ?_⟩
    simp [F, mapBaseChange_tmul]
    rfl
  let b1 : Module.Basis σ L (L ⊗[P] Ω[P⁄Q]) := (mvPolynomialBasis Q σ).baseChange L
  have : Module.Finite L (L ⊗[P] Ω[P⁄Q]) := Module.Finite.of_basis b1
  let e := b1.equiv b (Equiv.refl σ)
  have hinj : Function.Injective F := by
    have h2 : Function.Surjective (e.symm.toLinearMap ∘ₗ F) :=
      e.symm.surjective.comp hsurj
    have h3 := OrzechProperty.injective_of_surjective_endomorphism _ h2
    intro x y hxy
    exact h3 (by simp [hxy])
  rw [Algebra.formallyEtale_iff]
  constructor
  · have h0 : ∀ x : Ω[L⁄P], x = 0 := by
      intro x
      obtain ⟨w, rfl⟩ := map_surjective Q P L x
      obtain ⟨w', rfl⟩ := hsurj w
      exact (exact_mapBaseChange_map Q P L _).mpr ⟨w', rfl⟩
    exact ⟨fun x y => by rw [h0 x, h0 y]⟩
  · constructor
    intro x y
    have hδ : ∀ z, Algebra.H1Cotangent.δ Q P L z = 0 := by
      intro z
      apply hinj
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange Q P L _).mpr ⟨z, rfl⟩
    obtain ⟨x', rfl⟩ := (Algebra.H1Cotangent.exact_map_δ Q P L x).mp (hδ x)
    obtain ⟨y', rfl⟩ := (Algebra.H1Cotangent.exact_map_δ Q P L y).mp (hδ y)
    rw [Subsingleton.elim x' y']

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleOfDifferentials
