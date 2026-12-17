import Mathlib
import Desingularization.LogResolution.FunctionFieldModels.CotangentRank
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement

open IsLocalRing TensorProduct KaehlerDifferential Module

universe u
namespace Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen

variable (k B : Type u) [Field k] [CommRing B] [IsLocalRing B] [Algebra k B]

theorem _root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective : Function.Surjective (algebraMap B (ResidueField B)) :=
  Ideal.Quotient.mk_surjective

theorem _root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.ker_algebraMap_residueField : RingHom.ker (algebraMap B (ResidueField B)) = maximalIdeal B :=
  ker_residue

theorem _root_.Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.kerCotangentToTensor_injective [Algebra.FormallySmooth k (ResidueField B)] :
    Function.Injective (kerCotangentToTensor k B (ResidueField B)) := by
  have hs := _root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective B
  set f : B →ₐ[k] ResidueField B := IsScalarTower.toAlgHom k B (ResidueField B)
  have hsq : Function.Surjective f.kerSquareLift := by
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨Ideal.Quotient.mk _ y, f.kerSquareLift_mk y⟩
  have hnil : IsNilpotent (RingHom.ker f.kerSquareLift) := by
    refine ⟨2, ?_⟩
    have h1 := AlgHom.ker_kerSquareLift f
    have h2 : RingHom.ker f.kerSquareLift = RingHom.ker f.kerSquareLift.toRingHom := rfl
    rw [h2, h1, Ideal.cotangentIdeal_square, Ideal.zero_eq_bot]
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (ResidueField B)) f.kerSquareLift
    hsq hnil
  have hg : f.kerSquareLift.comp g = AlgHom.id k (ResidueField B) :=
    Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := k) hs).symm ⟨g, hg⟩
  exact Function.LeftInverse.injective (g := l) (fun x => by
    have := LinearMap.congr_fun hl x
    rwa [LinearMap.comp_apply, LinearMap.id_apply] at this)

section
variable {B}
theorem _root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.finrank_eq_finrank_cotangentSpace_add_of_exact {V W : Type u} [AddCommGroup V] [Module (ResidueField B) V] [Module B V]
    [IsScalarTower B (ResidueField B) V] [AddCommGroup W] [Module (ResidueField B) W]
    [FiniteDimensional (ResidueField B) V]
    (φ : CotangentSpace B →ₗ[B] V) (ψ : V →ₗ[ResidueField B] W) (hφ : Function.Injective φ)
    (hex : Function.Exact φ ψ) (hψ : Function.Surjective ψ) :
    finrank (ResidueField B) V = finrank (ResidueField B) (CotangentSpace B) +
      finrank (ResidueField B) W := by
  let φ' : CotangentSpace B →ₗ[ResidueField B] V := φ.extendScalarsOfSurjective (_root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective B)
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

theorem _root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.finrank_eq_finrank_cotangentSpace_add_of_eq_maximalIdeal {V W : Type u} [AddCommGroup V] [Module (ResidueField B) V] [Module B V]
    [IsScalarTower B (ResidueField B) V] [AddCommGroup W] [Module (ResidueField B) W]
    [FiniteDimensional (ResidueField B) V] (I : Ideal B) (hI : I = maximalIdeal B)
    (φ : I.Cotangent →ₗ[B] V) (ψ : V →ₗ[ResidueField B] W) (hφ : Function.Injective φ)
    (hex : Function.Exact φ ψ) (hψ : Function.Surjective ψ) :
    finrank (ResidueField B) V = finrank (ResidueField B) (CotangentSpace B) +
      finrank (ResidueField B) W := by
  subst hI
  exact _root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.finrank_eq_finrank_cotangentSpace_add_of_exact φ ψ hφ hex hψ

variable (B)
theorem _root_.Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.finrank_residueField_tensor_kaehlerDifferential [Algebra.FormallySmooth k (ResidueField B)]
    [Module.Finite B Ω[B⁄k]] :
    finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄k]) =
      finrank (ResidueField B) (CotangentSpace B) +
        finrank (ResidueField B) Ω[ResidueField B⁄k] :=
  _root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.finrank_eq_finrank_cotangentSpace_add_of_eq_maximalIdeal _ (_root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.ker_algebraMap_residueField B) (kerCotangentToTensor k B (ResidueField B))
    (mapBaseChange k B (ResidueField B)) (_root_.Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.kerCotangentToTensor_injective k B)
    (exact_kerCotangentToTensor_mapBaseChange k B _ (_root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective B))
    (mapBaseChange_surjective k B _ (_root_.Desingularization.SemistableReduction.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective B))
end

end Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen

