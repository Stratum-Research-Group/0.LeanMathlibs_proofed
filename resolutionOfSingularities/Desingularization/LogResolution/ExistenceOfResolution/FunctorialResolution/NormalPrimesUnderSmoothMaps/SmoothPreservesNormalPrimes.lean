import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.KrullAndNormalityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.PrimesUnderBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.SmoothPreservesNormalPrimes
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.smooth_preserves_normal_primes : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.SmoothPreservesNormalPrimes.{u} := by
  intro V V' _ _ g hg x' p hp hIC
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := V) (x := g.base x')
    (U := ⊤) trivial
  obtain ⟨U', hU', hxU', hU'sub⟩ := exists_isAffineOpen_mem_and_subset (X := V') (x := x')
    (U := g ⁻¹ᵁ U) hxU
  have e : U' ≤ g ⁻¹ᵁ U := hU'sub
  have hsm : (g.appLE U U' e).hom.Smooth :=
    HasRingHomProperty.appLE (P := @Smooth) g hg ⟨U, hU⟩ ⟨U', hU'⟩ e
  let : Algebra Γ(V, U) Γ(V', U') := (g.appLE U U' e).hom.toAlgebra
  let : Algebra Γ(V, U) (V.presheaf.stalk (g.base x')) :=
    TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨g.base x', hxU⟩
  let : Algebra Γ(V', U') (V'.presheaf.stalk x') :=
    TopCat.Presheaf.algebra_section_stalk V'.presheaf ⟨x', hxU'⟩
  have : Algebra.Smooth Γ(V, U) Γ(V', U') := hsm
  have h1 : IsLocalization.AtPrime (V.presheaf.stalk (g.base x'))
      (hU.primeIdealOf ⟨g.base x', hxU⟩).asIdeal := hU.isLocalization_stalk ⟨g.base x', hxU⟩
  have h2 : IsLocalization.AtPrime (V'.presheaf.stalk x')
      (hU'.primeIdealOf ⟨x', hxU'⟩).asIdeal := hU'.isLocalization_stalk ⟨x', hxU'⟩
  have hφ : (g.stalkMap x').hom.comp (algebraMap Γ(V, U) (V.presheaf.stalk (g.base x'))) =
      (algebraMap Γ(V', U') (V'.presheaf.stalk x')).comp (algebraMap Γ(V, U) Γ(V', U')) := by
    ext r
    simp [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isPrime_map_localization_of_smooth (hU'.primeIdealOf ⟨x', hxU'⟩).asIdeal
    (hU.primeIdealOf ⟨g.base x', hxU⟩).asIdeal (V.presheaf.stalk (g.base x'))
    (V'.presheaf.stalk x') (g.stalkMap x').hom hφ p

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.SmoothPreservesNormalPrimes
