import Mathlib
open IsLocalRing TensorProduct KaehlerDifferential Module

universe u
namespace Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus

variable (k B : Type u) [Field k] [CommRing B] [IsLocalRing B] [Algebra k B]

theorem algebraMap_residueField_surjective : Function.Surjective (algebraMap B (ResidueField B)) :=
  Ideal.Quotient.mk_surjective

theorem ker_algebraMap_residueField : RingHom.ker (algebraMap B (ResidueField B)) = maximalIdeal B :=
  ker_residue

section
variable {B}
theorem finrank_eq_finrank_cotangentSpace_add_of_exact {V W : Type u} [AddCommGroup V] [Module (ResidueField B) V] [Module B V]
    [IsScalarTower B (ResidueField B) V] [AddCommGroup W] [Module (ResidueField B) W]
    [FiniteDimensional (ResidueField B) V]
    (φ : CotangentSpace B →ₗ[B] V) (ψ : V →ₗ[ResidueField B] W) (hφ : Function.Injective φ)
    (hex : Function.Exact φ ψ) (hψ : Function.Surjective ψ) :
    finrank (ResidueField B) V = finrank (ResidueField B) (CotangentSpace B) +
      finrank (ResidueField B) W := by
  let φ' : CotangentSpace B →ₗ[ResidueField B] V := φ.extendScalarsOfSurjective (algebraMap_residueField_surjective B)
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ, finrank_top] at h1
  have h2 : LinearMap.ker ψ = LinearMap.range φ' := by
    ext x
    exact (hex x).trans (by simp [φ'])
  have h3 : finrank (ResidueField B) (LinearMap.range φ') =
      finrank (ResidueField B) (CotangentSpace B) :=
    LinearMap.finrank_range_of_inj (f := φ') hφ
  rw [h2, h3] at h1
  omega

theorem finrank_eq_finrank_cotangentSpace_add_of_eq_maximalIdeal {V W : Type u} [AddCommGroup V] [Module (ResidueField B) V] [Module B V]
    [IsScalarTower B (ResidueField B) V] [AddCommGroup W] [Module (ResidueField B) W]
    [FiniteDimensional (ResidueField B) V] (I : Ideal B) (hI : I = maximalIdeal B)
    (φ : I.Cotangent →ₗ[B] V) (ψ : V →ₗ[ResidueField B] W) (hφ : Function.Injective φ)
    (hex : Function.Exact φ ψ) (hψ : Function.Surjective ψ) :
    finrank (ResidueField B) V = finrank (ResidueField B) (CotangentSpace B) +
      finrank (ResidueField B) W := by
  subst hI
  exact finrank_eq_finrank_cotangentSpace_add_of_exact φ ψ hφ hex hψ

end

end Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus
