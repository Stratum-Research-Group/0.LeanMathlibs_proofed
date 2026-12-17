import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.SmoothMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAlongSmoothMaps
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regular_iff_along_smooth : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u} := by
  intro V W a w
  have := a.smooth
  have := V.lft
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  set f := a.f
  obtain ⟨U, hU, hfx, -⟩ := Opens.isBasis_iff_nbhd.mp V.X.isBasis_affineOpens (Opens.mem_top (f w))
  obtain ⟨U', hU', hx, e⟩ := Opens.isBasis_iff_nbhd.mp W.X.isBasis_affineOpens
    (show w ∈ f ⁻¹ᵁ U from hfx)
  have hU1 : IsAffineOpen U := hU
  have hU1' : IsAffineOpen U' := hU'
  let _ : Algebra Γ(V.X, U) Γ(W.X, U') := (f.appLE U U' e).hom.toAlgebra
  have : Algebra.Smooth Γ(V.X, U) Γ(W.X, U') := f.smooth_appLE hU1 hU1' e
  have : IsNoetherianRing Γ(V.X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU1⟩
  set p := hU1'.primeIdealOf ⟨w, hx⟩ with hp
  have hcomap : p.asIdeal.comap (algebraMap Γ(V.X, U) Γ(W.X, U')) =
      (hU1.primeIdealOf ⟨f w, e hx⟩).asIdeal :=
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU1 U' hU1' e hx).1)
  have A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_iff_comap_of_smooth (R := Γ(V.X, U)) p.asIdeal
  let := W.X.presheaf.algebra_section_stalk ⟨w, hx⟩
  have := hU1'.isLocalization_stalk ⟨w, hx⟩
  let := V.X.presheaf.algebra_section_stalk ⟨f w, e hx⟩
  have hlocY : IsLocalization.AtPrime (V.X.presheaf.stalk (f w))
      (p.asIdeal.comap (algebraMap Γ(V.X, U) Γ(W.X, U'))) := by
    have := hU1.isLocalization_stalk ⟨f w, e hx⟩
    convert this using 2
  let eX := IsLocalization.algEquiv p.asIdeal.primeCompl (W.X.presheaf.stalk w)
    (Localization.AtPrime p.asIdeal)
  let eY := IsLocalization.algEquiv (p.asIdeal.comap (algebraMap Γ(V.X, U) Γ(W.X, U'))).primeCompl
    (V.X.presheaf.stalk (f w))
    (Localization.AtPrime (p.asIdeal.comap (algebraMap Γ(V.X, U) Γ(W.X, U'))))
  have iX : IsRegularLocalRing (W.X.presheaf.stalk w) ↔
      IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    ⟨fun h => h.of_ringEquiv eX.toRingEquiv, fun h => h.of_ringEquiv eX.toRingEquiv.symm⟩
  have iY : IsRegularLocalRing (V.X.presheaf.stalk (f w)) ↔
      IsRegularLocalRing
        (Localization.AtPrime (p.asIdeal.comap (algebraMap Γ(V.X, U) Γ(W.X, U')))) :=
    ⟨fun h => h.of_ringEquiv eY.toRingEquiv, fun h => h.of_ringEquiv eY.toRingEquiv.symm⟩
  rw [iX, iY, A]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAlongSmoothMaps
