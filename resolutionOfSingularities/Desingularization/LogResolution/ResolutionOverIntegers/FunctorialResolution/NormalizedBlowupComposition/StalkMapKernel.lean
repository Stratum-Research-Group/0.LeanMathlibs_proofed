import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdeal
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel

theorem ker_stalkMap_eq_map_germ_ker_appLE {Z X : Scheme.{u}} (φ : Z ⟶ X) (z : Z) (V : X.Opens) (hV : IsAffineOpen V)
    (W : Z.Opens) (hW : IsAffineOpen W) (hzW : z ∈ W) (hle : W ≤ φ ⁻¹ᵁ V)
    (hs : Function.Surjective (φ.appLE V W hle)) :
    RingHom.ker (φ.stalkMap z).hom =
      (RingHom.ker (φ.appLE V W hle).hom).map (X.presheaf.germ V (φ z) (hle hzW)).hom := by
  apply le_antisymm
  · intro a ha
    rw [RingHom.mem_ker] at ha
    let := X.presheaf.algebra_section_stalk ⟨φ z, hle hzW⟩
    have := hV.isLocalization_stalk ⟨φ z, hle hzW⟩
    let := Z.presheaf.algebra_section_stalk ⟨z, hzW⟩
    have := hW.isLocalization_stalk ⟨z, hzW⟩
    obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj
      (hV.primeIdealOf ⟨φ z, hle hzW⟩).asIdeal.primeCompl a
    have ht : IsUnit (X.presheaf.germ V (φ z) (hle hzW) (t : Γ(X, V))) :=
      IsLocalization.map_units (X.presheaf.stalk (φ z)) t
    have hst' : a * X.presheaf.germ V (φ z) (hle hzW) (t : Γ(X, V)) =
        X.presheaf.germ V (φ z) (hle hzW) s := hst
    have h0 : Z.presheaf.germ W z hzW ((φ.appLE V W hle).hom s) = 0 := by
      rw [AffineStalkIdeal.germ_appLE_eq_stalkMap_germ, ← hst', map_mul, ha, zero_mul]
    have h0' : algebraMap Γ(Z, W) (Z.presheaf.stalk z) ((φ.appLE V W hle).hom s) = 0 := h0
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal.primeCompl (Z.presheaf.stalk z) _).mp h0'
    obtain ⟨t', ht'⟩ := hs (m : Γ(Z, W))
    have hmu : IsUnit (Z.presheaf.germ W z hzW (m : Γ(Z, W))) :=
      IsLocalization.map_units (Z.presheaf.stalk z) m
    rw [← ht', AffineStalkIdeal.germ_appLE_eq_stalkMap_germ] at hmu
    have hu : IsUnit (X.presheaf.germ V (φ z) (hle hzW) t') := isUnit_of_map_unit _ _ hmu
    have hmem : t' * s ∈ RingHom.ker (φ.appLE V W hle).hom := by
      rw [RingHom.mem_ker, map_mul, ht']
      exact hm
    have h1 := Ideal.mem_map_of_mem (X.presheaf.germ V (φ z) (hle hzW)).hom hmem
    rw [map_mul, Ideal.unit_mul_mem_iff_mem _ hu, ← hst'] at h1
    exact (Ideal.mul_unit_mem_iff_mem _ ht).mp h1
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs0
    rw [RingHom.mem_ker] at hs0
    rw [Ideal.mem_comap, RingHom.mem_ker, ← AffineStalkIdeal.germ_appLE_eq_stalkMap_germ φ V W hle z hzW, hs0, map_zero]

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel
