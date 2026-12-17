import Mathlib
namespace Desingularization.FunctorialResolution.JetTubes.FieldMembership

theorem injective_of_mvPolynomial_map {σ R B L : Type*} [CommRing R] [CommRing B] [CommRing L] (φ : R →+* B)
    (hφ : Function.Injective φ) (ψ : MvPolynomial σ B →+* L) (hψ : Function.Injective ψ)
    (F : MvPolynomial σ R →+* L) (hC : ∀ c, F (MvPolynomial.C c) = ψ (MvPolynomial.C (φ c)))
    (hX : ∀ z, F (MvPolynomial.X z) = ψ (MvPolynomial.X z)) : Function.Injective F := by
  have h : F = ψ.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [hC]
    · intro z
      simp [hX]
  rw [h]
  exact hψ.comp (MvPolynomial.map_injective φ hφ)

end Desingularization.FunctorialResolution.JetTubes.FieldMembership
