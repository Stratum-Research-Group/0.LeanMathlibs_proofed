import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalRingHomSurjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.OpenImmersionOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ChartMapBirational
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.chartMap_birational {p : ℕ} [Fact p.Prime] {s sB : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (XB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p sB) (ρ : X.V ⟶ XB.V)
    (hπ : X.π = XB.π.comap ρ) (U : XB.V.Opens) (hU : (U : Set XB.V) = (XB.π.support : Set XB.V)ᶜ) [IsIso (ρ ∣_ U)]
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart XB.V p) [IsOpenImmersion χ.c] [IsOpenImmersion χB.c]
    [IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p})] [IsDomain (χB.S ⧸ Ideal.span {χB.C.equation p})]
    (hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (f : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* (χ.S ⧸ Ideal.span {χ.C.equation p}))
    (hf2 : Spec.map (CommRingCat.ofHom f) ≫ χB.c = χ.c ≫ ρ) :
    Function.Injective f ∧ ∀ x, ∃ a c, c ≠ 0 ∧ f c * x = f a := by
  have hx0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.monomial_ne_zero_of_span_eq X χ hsp
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hx0
  haveI : IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i))) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have hlinj : Function.Injective (algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))) :=
    IsLocalization.injective _ hle
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom ((algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))).comp f))) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isOpenImmersion_of_off_center ρ X.π XB.π hπ U hU (Spec.map (CommRingCat.ofHom (algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i))))) ≫ χ.c) χB.c _ ?_ ?_
    · rw [show CommRingCat.ofHom ((algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})
          (∏ i, χ.C.coord i ^ χ.C.α i)))).comp f) = CommRingCat.ofHom f ≫ CommRingCat.ofHom (algebraMap _ _) from rfl,
        Spec.map_comp, Category.assoc, hf2, Category.assoc]
    · intro y hy
      have h1 : (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (Ideal.Quotient.mk
          (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))))) y ∈ (X.π.comap χ.c).support := by
        rw [Scheme.IdealSheafData.support_comap]; exact hy
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le] at h1
      have h2 : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) := by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff, hsp]
        exact Ideal.subset_span (Set.mem_singleton _)
      have h3 := h1 h2
      let y' : PrimeSpectrum (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i))) := y
      have h4 : algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))
          (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)) ∈ y'.asIdeal := h3
      exact y'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h4 (IsLocalization.Away.algebraMap_isUnit _))
  obtain ⟨hi', hf'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.injective_and_fraction_of_openImmersion ((algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))).comp f)
  refine ⟨fun a b h => hi' (by simp only [RingHom.comp_apply, h]), fun x => ?_⟩
  obtain ⟨a, c, hc, h⟩ := hf' (algebraMap _ _ x)
  refine ⟨a, c, hc, hlinj ?_⟩
  simp only [RingHom.comp_apply] at h
  rw [map_mul, h]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ChartMapBirational
