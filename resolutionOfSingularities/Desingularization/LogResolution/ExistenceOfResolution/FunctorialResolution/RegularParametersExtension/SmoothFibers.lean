import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.SmoothMaps
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension.SmoothFibers
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension.isRegularLocalRing_fiber_of_smooth {X Y : Scheme.{u}} (f : Y ⟶ X) [Smooth f] (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y ⧸
      (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom) := by
  obtain ⟨U, hU, hfx, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top (f y))
  obtain ⟨U', hU', hx, e⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ f ⁻¹ᵁ U from hfx)
  have hU1 : IsAffineOpen U := hU
  have hU1' : IsAffineOpen U' := hU'
  let _ : Algebra Γ(X, U) Γ(Y, U') := (f.appLE U U' e).hom.toAlgebra
  have : Algebra.Smooth Γ(X, U) Γ(Y, U') := f.smooth_appLE hU1 hU1' e
  set P := (hU1'.primeIdealOf ⟨y, hx⟩).asIdeal with hP
  have hcomap : P.comap (algebraMap Γ(X, U) Γ(Y, U')) = (hU1.primeIdealOf ⟨f y, e hx⟩).asIdeal :=
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU1 U' hU1' e hx).1)
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_fiber_of_smooth (R := Γ(X, U)) P
  let := Y.presheaf.algebra_section_stalk ⟨y, hx⟩
  have := hU1'.isLocalization_stalk ⟨y, hx⟩
  let := X.presheaf.algebra_section_stalk ⟨f y, e hx⟩
  have hlocX := hU1.isLocalization_stalk ⟨f y, e hx⟩
  let eY := IsLocalization.algEquiv P.primeCompl (Y.presheaf.stalk y) (Localization.AtPrime P)
  set p := P.comap (algebraMap Γ(X, U) Γ(Y, U')) with hp
  have hmA : maximalIdeal (X.presheaf.stalk (f y)) =
      p.map (algebraMap Γ(X, U) (X.presheaf.stalk (f y))) := by
    rw [hcomap]; exact (IsLocalization.AtPrime.map_eq_maximalIdeal _ _).symm
  have hcomp : (f.stalkMap y).hom.comp (algebraMap Γ(X, U) (X.presheaf.stalk (f y))) =
      (algebraMap Γ(Y, U') (Y.presheaf.stalk y)).comp (algebraMap Γ(X, U) Γ(Y, U')) := by
    ext a
    show f.stalkMap y (X.presheaf.germ U (f y) (e hx) a) = Y.presheaf.germ U' y hx (f.appLE U U' e a)
    refine (Scheme.Hom.germ_stalkMap_apply f U y (e hx) a).trans ?_
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  have hJ : (p.map (algebraMap Γ(X, U) Γ(Y, U'))).map (algebraMap Γ(Y, U') (Localization.AtPrime P)) =
      ((maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom).map (eY : _ →+* _) := by
    rw [hmA, Ideal.map_map (algebraMap _ (X.presheaf.stalk (f y))) (f.stalkMap y).hom, hcomp,
      Ideal.map_map, Ideal.map_map]
    congr 1
    ext s
    exact (eY.commutes _).symm
  exact @IsRegularLocalRing.of_ringEquiv _ _ h1 _ _ (Ideal.quotientEquiv _ _ eY.toRingEquiv hJ).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension.SmoothFibers
