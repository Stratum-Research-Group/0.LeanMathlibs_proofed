import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.SmoothMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.RegularityUnderSmoothMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isRegularLocalRing_stalk_iff_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsLocallyNoetherian Y] (w : X) :
    IsRegularLocalRing (X.presheaf.stalk w) ↔ IsRegularLocalRing (Y.presheaf.stalk (f w)) := by
  obtain ⟨U, hU, hfx, -⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (Opens.mem_top (f w))
  obtain ⟨U', hU', hx, e⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show w ∈ f ⁻¹ᵁ U from hfx)
  have hU1 : IsAffineOpen U := hU
  have hU1' : IsAffineOpen U' := hU'
  let _ : Algebra Γ(Y, U) Γ(X, U') := (f.appLE U U' e).hom.toAlgebra
  have : Algebra.Smooth Γ(Y, U) Γ(X, U') := f.smooth_appLE hU1 hU1' e
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU1⟩
  set p := hU1'.primeIdealOf ⟨w, hx⟩ with hp
  have A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_iff_comap_of_smooth (R := Γ(Y, U)) p.asIdeal
  let := X.presheaf.algebra_section_stalk ⟨w, hx⟩
  have := hU1'.isLocalization_stalk ⟨w, hx⟩
  let := Y.presheaf.algebra_section_stalk ⟨f w, e hx⟩
  have hlocY : IsLocalization.AtPrime (Y.presheaf.stalk (f w))
      (p.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, U'))) := by
    have := hU1.isLocalization_stalk ⟨f w, e hx⟩
    convert this using 2
    exact congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU1 U' hU1' e hx).1)
  let eX := IsLocalization.algEquiv p.asIdeal.primeCompl (X.presheaf.stalk w)
    (Localization.AtPrime p.asIdeal)
  let eY := IsLocalization.algEquiv (p.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, U'))).primeCompl
    (Y.presheaf.stalk (f w)) (Localization.AtPrime (p.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, U'))))
  have iX : IsRegularLocalRing (X.presheaf.stalk w) ↔
      IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    ⟨fun h => h.of_ringEquiv eX.toRingEquiv, fun h => h.of_ringEquiv eX.toRingEquiv.symm⟩
  have iY : IsRegularLocalRing (Y.presheaf.stalk (f w)) ↔
      IsRegularLocalRing (Localization.AtPrime (p.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, U')))) :=
    ⟨fun h => h.of_ringEquiv eY.toRingEquiv, fun h => h.of_ringEquiv eY.toRingEquiv.symm⟩
  rw [iX, iY, A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isLocallyNoetherian_of_isBlowup {X B : Scheme.{u}} [IsLocallyNoetherian X] {π : B ⟶ X}
    {I : X.IdealSheafData} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) : IsLocallyNoetherian B := by
  have := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (X := X) (π := π) (I := I) hb
  exact LocallyOfFiniteType.isLocallyNoetherian π

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.exists_regular_blowup_iff_of_smooth_surjective {F F' : Scheme.{u}} (g : F' ⟶ F) [Smooth g] [Surjective g] [IsLocallyNoetherian F]
    (K : F.IdealSheafData) :
    (∃ (B : Scheme.{u}) (π : B ⟶ F), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π K ∧ ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) ↔
    (∃ (B : Scheme.{u}) (π : B ⟶ F'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (K.comap g) ∧
      ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) := by
  constructor
  · rintro ⟨B, π, hb, hr⟩
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isLocallyNoetherian_of_isBlowup hb
    refine ⟨pullback π g, pullback.snd π g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change F F' B π K g hb, fun b => ?_⟩
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isRegularLocalRing_stalk_iff_of_smooth (pullback.fst π g) b).2 (hr _)
  · rintro ⟨B', π', hb', hr'⟩
    obtain ⟨B, π, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf F K
    have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π K := hb
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isLocallyNoetherian_of_isBlowup hb
    have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change F F' B π K g hb
    obtain ⟨h, hh, -⟩ := hb'.2 _ (pullback.snd π g) hp.1
    obtain ⟨k, hk, -⟩ := hp.2 _ π' hb'.1
    have e1 : h ≫ k = 𝟙 _ :=
      (hp.2 _ _ hp.1).unique (show (h ≫ k) ≫ pullback.snd π g = pullback.snd π g by
        rw [Category.assoc, hk, hh]) (Category.id_comp _)
    have e2 : k ≫ h = 𝟙 _ :=
      (hb'.2 _ _ hb'.1).unique (show (k ≫ h) ≫ π' = π' by rw [Category.assoc, hh, hk])
        (Category.id_comp _)
    have : IsIso h := ⟨k, e1, e2⟩
    refine ⟨B, π, hb, fun b => ?_⟩
    obtain ⟨y, rfl⟩ := (pullback.fst π g).surjective b
    have : IsLocallyNoetherian F' := LocallyOfFiniteType.isLocallyNoetherian g
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isLocallyNoetherian_of_isBlowup hb'
    have h1 : IsRegularLocalRing ((pullback π g).presheaf.stalk y) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isRegularLocalRing_stalk_iff_of_smooth h y).2 (hr' _)
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isRegularLocalRing_stalk_iff_of_smooth (pullback.fst π g) y).1 h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.RegularityUnderSmoothMaps
