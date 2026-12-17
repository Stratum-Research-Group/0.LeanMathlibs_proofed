import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.ImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.LocalFactorization
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.exists_factor_of_local {R : Type u} [CommRing R] [IsLocalRing R] {Y : Scheme.{u}} (l : Spec (CommRingCat.of R) ⟶ Y)
    (χz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χz.c] (hz : l.base (IsLocalRing.closedPoint R) ∈ Set.range χz.c.base) :
    ∃ φ : (χz.S ⧸ Ideal.span {χz.C.equation p}) →+* R, Spec.map (CommRingCat.ofHom φ) ≫ χz.c = l := by
  have hr : Set.range l.base ⊆ Set.range χz.c.base := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map l.continuous).mem_open
      (IsOpenImmersion.isOpen_range χz.c) hz
  refine ⟨(Spec.preimage (IsOpenImmersion.lift χz.c l hr)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.chart_quotient_ideal_fg {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) [IsOpenImmersion χz.c]
    (I : Ideal (χz.S ⧸ Ideal.span {χz.C.equation p})) : I.FG := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData X
  have := isLocallyNoetherian_of_isOpenImmersion χz.c
  have h : IsNoetherianRing Γ(Spec (CommRingCat.of (χz.S ⧸ Ideal.span {χz.C.equation p})), ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have : IsNoetherianRing (χz.S ⧸ Ideal.span {χz.C.equation p}) :=
    isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso (CommRingCat.of _)).commRingCatIsoToRingEquiv
  exact IsNoetherian.noetherian I

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.comap_eq_span_singleton {Y : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (J : Y.IdealSheafData) (g : χ.S)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) g} : Set (χ.S ⧸ Ideal.span {χ.C.equation p}))) :
    J.comap χ.c = _root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) g}) := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap χ.c)
  rw [hI] at h ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal] at h
  rw [SetLike.coe_injective h]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.LocalFactorization
